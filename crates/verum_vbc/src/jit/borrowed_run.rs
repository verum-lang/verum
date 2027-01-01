//! Link a straight-line sequence of verified readers into one native entry.
//!
//! None of the children can publish a write, call the runtime, or depend on
//! an earlier result. Only the common receiver and this invocation's view
//! table are live on entry. A side exit discards the scratch window, leaving
//! dispatch at its already charged Ref or Call. On success publish the final binding
//! of every destination, including surviving loans and temporaries.
use super::{
    FunctionId, InterpreterResult, InterpreterState, JitArrayView, JitCache, List, MAX_JIT_VIEWS,
    NATIVE_FUEL, NativeViews, Reg, STACK_REG_WINDOW, STATUS_NORMAL_RETURN, Value, ValueRep,
    VerifiedArrayViewParam,
    borrowed_calls::{BorrowedRoute, Operation},
    fits_unmetered, live_allowance, run_counted_window,
};
use crate::interpreter::dispatch_table::handlers;
use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};

#[cfg(any(test, target_arch = "aarch64"))]
mod pair;
#[cfg(any(test, target_arch = "aarch64"))]
pub(crate) use pair::{GateOp, PairGate};
#[cfg(any(test, target_arch = "aarch64"))]
pub(super) use pair::{Suffix, resolve_suffix};

pub(super) const MAX_READERS: usize = 16;
const MAX_VIEWS: usize = MAX_JIT_VIEWS * MAX_READERS;
const _: () = assert!((STACK_REG_WINDOW + MAX_READERS) * 8 < 4096 && MAX_VIEWS * 16 < 4096);

/// Every child uses the same register prefix. A group keeps its results
/// immediately above the widest native frame, including inline scratch.
/// Guest depth and frame capacity are independent admission constraints.
#[derive(Clone, Copy)]
pub(super) struct ReaderWindow(u16);

impl ReaderWindow {
    pub(super) fn new(registers: u16) -> Option<Self> {
        (1..=super::verify::MAX_JIT_REGISTERS)
            .contains(&registers)
            .then_some(Self(registers))
    }

    pub(super) fn registers(self) -> usize {
        usize::from(self.0)
    }

    // A single call writes its result through the ordinary ABI out pointer.
    #[inline]
    fn slots(self, readers: usize) -> usize {
        self.registers() + if readers == 1 { 0 } else { readers }
    }
}

/// RX addresses belong to the owning cache, including a reused unary entry.
pub(super) struct Reader {
    pub(super) entry_ptr: usize,
    pub(super) view_start: u16,
}

// Each child uses its original contiguous ABI slice. Only its root and
// projections first encountered here require live validation in this window.
struct ViewWindow {
    start: u16,
    len: u16,
    checks: List<VerifiedArrayViewParam>,
}

#[derive(Default)]
struct ViewPlan {
    slots: usize,
    windows: List<ViewWindow>,
    copies: List<(u16, u16)>,
}

impl ViewPlan {
    /// Link longest layouts first so a prefix can share its base regardless
    /// of call order. Only the offsets change, never the order of the calls.
    #[cold]
    fn pack(layouts: &[&[VerifiedArrayViewParam]], readers: &mut [Reader]) -> Option<Self> {
        use super::verify::ViewKind;

        if readers.len() != layouts.len() || readers.len() > MAX_READERS {
            return None;
        }
        let root = *layouts.first()?.first()?;
        let ViewKind::Record { field_count, .. } = root.kind else {
            return None;
        };
        let mut order = std::array::from_fn::<_, MAX_READERS, _>(|i| i);
        let order = &mut order[..layouts.len()];
        order.sort_unstable_by_key(|&i| (std::cmp::Reverse(layouts[i].len()), i));
        let mut plan = Self {
            windows: List::with_capacity(1),
            ..Self::default()
        };
        for (pos, &i) in order.iter().enumerate() {
            let layout = layouts[i];
            if layout.first() != Some(&root) || layout.len() > MAX_JIT_VIEWS {
                return None;
            }
            if let Some(&prefix) = order[..pos]
                .iter()
                .find(|&&j| layouts[j].starts_with(layout))
            {
                readers[i].view_start = readers[prefix].view_start;
                continue;
            }
            let start = u16::try_from(plan.slots).ok()?;
            readers[i].view_start = start;
            let mut checks = if start == 0 {
                List::with_capacity(layout.len())
            } else {
                List::new()
            };
            for (slot, &param) in layout.iter().enumerate() {
                if param.writable || param.param_idx != 0 || usize::from(param.view_idx) != slot {
                    return None;
                }
                if slot == 0 {
                    if start == 0 {
                        checks.push(param);
                    }
                    continue;
                }
                // Nested native calls map their projections back to this
                // reader's sole Record. No derived descriptor owns a child.
                if !matches!(param.kind, ViewKind::RecordFieldArray {
                    owner_view_idx: 0, field_idx, ..
                } if field_idx < field_count)
                {
                    return None;
                }
                // Kind includes field, representation, length and owner.
                // The local slot may differ between two verified readers.
                if let Some(src) = plan.windows.iter().find_map(|w| {
                    w.checks
                        .iter()
                        .find(|vp| vp.kind == param.kind)
                        .map(|vp| w.start + u16::from(vp.view_idx))
                }) {
                    plan.copies.push((src, start + u16::from(param.view_idx)));
                } else {
                    checks.push(param);
                }
            }
            plan.slots += layout.len();
            plan.windows.push(ViewWindow {
                start,
                len: layout.len() as u16,
                checks,
            });
        }
        Some(plan)
    }

    /// One unshifted window, each descriptor checked in place. Include
    /// the record type, field ordinal, representation and length in equality.
    fn checked_suffix<'a>(&'a self, previous: &Self) -> Option<&'a [VerifiedArrayViewParam]> {
        let direct = |p: &Self, w: &ViewWindow| {
            p.copies.is_empty()
                && p.slots != 0
                && w.start == 0
                && usize::from(w.len) == p.slots
                && w.checks.len() == p.slots
        };
        let ([a], [b]) = (previous.windows.as_slice(), self.windows.as_slice()) else {
            return None;
        };
        if !direct(previous, a) || !direct(self, b) {
            return None;
        }
        let prefix = previous.slots.min(self.slots);
        if a.checks.as_slice()[..prefix] != b.checks.as_slice()[..prefix] {
            return None;
        }
        Some(&b.checks.as_slice()[prefix..])
    }

    #[inline]
    fn resolve(
        &self,
        state: &InterpreterState,
        reference: Value,
        views: &mut [JitArrayView],
    ) -> bool {
        if views.len() != self.slots {
            return false;
        }
        for window in &self.windows {
            let start = usize::from(window.start);
            if start != 0 {
                views[start] = views[0];
            }
            if !window.checks.is_empty()
                && !handlers::jit_views::resolve_reader_views(
                    state,
                    state.reg_base(),
                    Some(reference),
                    0,
                    window.checks.as_slice(),
                    &mut views[start..start + usize::from(window.len)],
                )
            {
                return false;
            }
        }
        // Sources are always independently checked slots. None of the
        // copied fields participate in a subsequent check.
        for &(src, dst) in &self.copies {
            views[usize::from(dst)] = views[usize::from(src)];
        }
        true
    }
}

pub(super) struct Group {
    entry: usize,
    // Attribute an unwrapped child to the Ref that dispatched it.
    #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
    callee: FunctionId,
    receiver: Reg,
    staged: Option<Reg>,
    resume: u32,
    operations: u32,
    frames: usize,
    room: usize,
    window: ReaderWindow,
    // Maximum initialized prefixes needed by any reachable window.
    scratch_words: u16,
    scratch_views: u16,
    segments: u64,
    loops: bool,
    // Includes a possible outgoing loan. That call has no native result.
    loans: u8,
    views: ViewPlan,
    results: List<ValueRep>,
    // 0 = guest receiver carrier, 1.. = one-based result in native order.
    writes: List<(Reg, u8)>,
    slots: handlers::ReaderSlots,
    edge: Option<verum_common::Heap<handlers::ReaderEdge>>,
    #[cfg(target_arch = "aarch64")]
    paired: Option<pair::Paired>,
    #[cfg(test)]
    pub(super) transfer_attempts: std::sync::atomic::AtomicU64,
}

#[cfg(feature = "dispatch_samples")]
#[derive(Default, Clone, Copy)]
pub(super) struct ReaderPublications {
    pub(super) windows: u64,
    pub(super) pair_first: u64,
    pub(super) pair_second: u64,
}

impl JitCache {
    /// Successfully committed shared-receiver groups.
    pub fn borrowed_sequence_exits(&self) -> u64 {
        self.borrowed_exits
    }

    /// Individual guest calls completed inside those groups.
    pub fn borrowed_sequence_calls(&self) -> u64 {
        self.borrowed_calls_count
    }

    /// Additional native reader windows committed before returning to
    /// dispatch. A multi-call window counts once in the return ledger and
    /// adds no transfer. A declined or faulting window adds none.
    #[cfg(feature = "dispatch_samples")]
    pub fn borrowed_window_transfers(&self) -> u64 {
        self.borrowed_window_transfers
    }

    #[cold]
    fn link_readers(
        &mut self,
        state: &mut InterpreterState,
        caller: FunctionId,
        pc: u32,
    ) -> Option<u16> {
        let sequence = self.borrowed_sequence(&state.module, caller, pc)?;
        let loan = handlers::borrowed_receiver(state, sequence.receiver)?;
        let argument_value = if sequence.staged.is_some() {
            state.get_reg(sequence.receiver)
        } else {
            loan.reference
        };
        let mut group = Group {
            entry: 0,
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            callee: caller,
            receiver: sequence.receiver,
            staged: sequence.staged,
            resume: sequence.resume_pc(sequence.len())?,
            operations: u32::try_from(sequence.len()).ok()?,
            frames: 0,
            room: 0,
            window: ReaderWindow(1),
            scratch_words: 0,
            scratch_views: 0,
            segments: 0,
            loops: false,
            loans: 0,
            views: ViewPlan::default(),
            results: List::new(),
            writes: List::new(),
            slots: handlers::ReaderSlots::default(),
            edge: None,
            #[cfg(target_arch = "aarch64")]
            paired: None,
            #[cfg(test)]
            transfer_attempts: Default::default(),
        };
        let mut readers = List::new();
        let mut layouts: [&[VerifiedArrayViewParam]; MAX_READERS] = [&[]; MAX_READERS];
        let mut bindings = [None; STACK_REG_WINDOW];
        let mut refs = 0;
        let mut owners = usize::from(sequence.staged.is_some());
        for i in 0..sequence.len() {
            let step = sequence.step(i)?;
            let (dst, binding) = match step.operation {
                Operation::Ref { dst } => {
                    refs += 1;
                    (dst, 0)
                }
                Operation::Mov { dst, src } if src == sequence.receiver && sequence.staged.is_some() => {
                    owners += 1;
                    (dst, 0)
                }
                Operation::Mov { dst, src } => (dst, bindings[usize::from(src.0)]?),
                Operation::Call {
                    dst,
                    argument,
                    callee,
                    entry,
                } => {
                    if group.results.len() == MAX_READERS
                        || (bindings[usize::from(argument.0)] != Some(0)
                            && !(i == 0 && sequence.staged == Some(argument)))
                        || entry.view_params().first()?.kind != sequence.required
                    {
                        return None;
                    }
                    if !handlers::borrowed_site(
                        state,
                        sequence.caller,
                        step.pc,
                        callee,
                        dst,
                        argument,
                        step.next_pc,
                        argument_value,
                    ) {
                        self.defer_borrowed_group(caller, pc, step.pc);
                        return None;
                    }
                    #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
                    {
                        group.callee = callee;
                    }
                    group.frames = group.frames.max(1 + usize::from(entry.nested_frames));
                    // Inlined temporaries belong to the native window. The
                    // guest frame bound already includes the inlined child.
                    let room = usize::from(entry.frame_reg_count)
                        .checked_add(usize::try_from(entry.nested_registers).ok()?)?;
                    group.room = group.room.max(room);
                    let child = ReaderWindow::new(entry.register_count())?;
                    group.window.0 = group.window.0.max(child.0);
                    group.segments = group.segments.checked_add(entry.max_segment_steps)?;
                    group.loops |= entry.has_backedge;
                    layouts[readers.len()] = entry.view_params();
                    readers.push(Reader {
                        entry_ptr: entry.entry_ptr,
                        view_start: 0,
                    });
                    group.results.push(entry.return_rep());
                    (dst, group.results.len() as u8)
                }
            };
            bindings[usize::from(dst.0)] = Some(binding);
        }
        if refs + owners != readers.len() + usize::from(sequence.prepares_call)
            || (owners > 0 && refs > 0)
            || readers.is_empty()
        {
            return None;
        }
        group.loans = u8::try_from(refs).ok()?;
        group.views = ViewPlan::pack(&layouts[..readers.len()], readers.as_mut_slice())?;
        group.scratch_words = u16::try_from(group.window.slots(group.results.len())).ok()?;
        group.scratch_views = u16::try_from(group.views.slots).ok()?;
        for (i, binding) in bindings.iter().enumerate() {
            if let Some(id) = binding {
                group.writes.push((Reg(i as u16), *id));
            }
        }
        // The first staged argument is a live input, not another write.
        // Include its slot in every sealed-local conflict check.
        let staged = group.staged.map(|arg| (arg, 0));
        group.slots = handlers::ReaderSlots::link(
            group.receiver,
            group.writes.iter().chain(staged.iter()),
        );
        // The sole parameter is an immutable view. Its register is the
        // zero placeholder in the native window. No wrapper or RX allocation
        // is needed, and no view address survives the invocation.
        if let [reader] = readers.as_slice() {
            if reader.view_start != 0 {
                return None;
            }
            group.entry = reader.entry_ptr;
            return self.install_borrowed_group(&state.module, caller, pc, group);
        }
        #[cfg(target_arch = "aarch64")]
        let bytes = super::aarch64::emit_borrowed_group(readers.as_slice(), group.window).ok()?;
        #[cfg(target_arch = "x86_64")]
        let bytes = super::x86_64::emit_borrowed_group(readers.as_slice(), group.window);
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        let bytes = List::<u8>::new();
        if bytes.is_empty() {
            return None;
        }
        group.entry = self.arena.allocate(bytes.as_slice()).ok()?.as_ptr() as usize;
        self.install_borrowed_group(&state.module, caller, pc, group)
    }

    // Keep preparation and deferred-site probes off the installed route.
    // Reuse the exact ordinal just resolved by installation in this body.
    #[cold]
    #[inline(never)]
    fn resolve_readers(
        &mut self,
        state: &mut InterpreterState,
        caller: FunctionId,
        pc: u32,
        route: BorrowedRoute,
    ) -> Option<u16> {
        if route == BorrowedRoute::Prepare
            && (!self.prepare_borrowed_calls(&state.module, caller, pc)
                || !self.borrowed_group_can_link(caller, pc, |operand| {
                    handlers::borrowed_site_present(state, caller, operand)
                }))
        {
            return None;
        }
        self.link_readers(state, caller, pc)
    }

    fn run_readers(
        &mut self,
        frame: ReaderFrame<'_>,
        pc: u32,
        route: BorrowedRoute,
    ) -> InterpreterResult<bool> {
        let caller = frame.caller;
        let index = match route {
            BorrowedRoute::Native(index) => index,
            BorrowedRoute::Prepare | BorrowedRoute::Link => {
                let Some(index) = self.resolve_readers(frame.state, caller, pc, route) else {
                    return Ok(false);
                };
                index
            }
        };
        let Some(body) = self.reader_body(caller) else {
            return Ok(false);
        };
        let Some(group) = body.native_at(pc, index) else {
            return Ok(false);
        };
        let count = group.results.len() as u64;
        let mut returned = 0;
        #[cfg(feature = "dispatch_samples")]
        let mut physical = self.native_returns;
        #[cfg(feature = "dispatch_samples")]
        let mut published = self.reader_publications;
        let result = group.invoke(
            frame,
            body,
            &mut returned,
            #[cfg(feature = "dispatch_samples")]
            &mut physical,
            #[cfg(all(feature = "dispatch_samples", target_arch = "aarch64"))]
            &mut published,
        );
        #[cfg(feature = "dispatch_samples")]
        {
            self.native_returns = physical;
            published.windows = published.windows.saturating_add(returned);
            self.reader_publications = published;
            // Only publish_window increments returned, after publication.
            self.borrowed_window_transfers = self
                .borrowed_window_transfers
                .saturating_add(returned.saturating_sub(1));
        }
        if count > 1 && returned != 0 {
            self.borrowed_exits = self.borrowed_exits.saturating_add(1);
            self.borrowed_calls_count = self.borrowed_calls_count.saturating_add(count);
        }
        // Every published result is final even if a later reader fails.
        self.exits.returned = self.exits.returned.saturating_add(returned);
        result
    }
}

/// One uninterrupted dispatch in a validated guest frame. The borrow
/// ends before the cache returns to dispatch, even on a failed transfer.
/// No live binding survives a return to the dispatcher.
struct ReaderFrame<'a> {
    state: &'a mut InterpreterState,
    caller: FunctionId,
}

impl<'a> ReaderFrame<'a> {
    #[inline]
    fn open(state: &'a mut InterpreterState, caller: FunctionId) -> Option<Self> {
        if live_allowance(state, state.config.max_instructions).is_some()
            || !handlers::can_group_readers(state, caller)
        {
            return None;
        }
        Some(Self { state, caller })
    }
}

/// One binding for an uninterrupted invocation. `Body::read` excludes the
/// receiver from every reader write. `ReaderEdge::link` also excludes it
/// from both scalar output sets, including destinations of trivial drops.
/// No edge can switch frames, invoke guest code or mutate heap storage.
/// Capacity is invariant, but demand and publication rights are per group.
struct ReaderInputs {
    loan: handlers::ReaderLoan,
    frames: usize,
    registers: usize,
}

struct Admission {
    reference: Value,
    charged: u64,
}

// Never allocate a box for a speculative return, even when the next
// instruction overwrites it. Replay wide values at their guest boundary.
#[inline]
fn scalar_result(rep: ValueRep, raw: i64) -> Option<Value> {
    match rep {
        ValueRep::UnboxedI64 if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&raw) => {
            Some(Value::from_i64(raw))
        }
        ValueRep::UnboxedBool => Some(Value::from_bool(raw != 0)),
        ValueRep::UnboxedF64 => Some(Value::from_f64(f64::from_bits(raw as u64))),
        _ => None,
    }
}

impl Group {
    fn direct_successor(&self, next: &Self) -> bool {
        self.receiver == next.receiver
            && next.loans == 1
            && next.results.len() == 1
            && next.views.checked_suffix(&self.views).is_some()
    }

    /// Enter an already verified unary chain after a multi-result window.
    /// Only the first window may be fused, and it cannot emit a native pair.
    #[cold]
    pub(super) fn link_group_exit(
        &mut self,
        module: &crate::module::VbcModule,
        caller: FunctionId,
        readers: usize,
        next: &Self,
        boundary: (u32, u16),
    ) {
        if self.edge.is_some()
            || !(2..MAX_READERS).contains(&readers)
            || self.results.len() != readers
            || usize::from(self.loans) != readers
            || !self.direct_successor(next)
        {
            return;
        }
        // All results were published before the edge. Preserve their
        // actual ordinals so a loan can never be imported as a scalar.
        self.edge = handlers::ReaderEdge::link(
            module,
            caller,
            self.resume,
            self.receiver,
            &self.writes,
            self.loans,
            boundary,
        );
        self.reserve_successor(boundary.1, next);
    }

    // Check the complete static layout at the one transition to a
    // ready pair. Retain neither the neighboring address nor a live view.
    #[cold]
    pub(super) fn link_edge(
        &mut self,
        module: &crate::module::VbcModule,
        caller: FunctionId,
        next: &Self,
        boundary: (u32, u16),
        _arena: &mut super::ExecCodeArena,
    ) {
        if self.loans == 1 && self.results.len() == 1 && self.direct_successor(next) {
            self.edge = handlers::ReaderEdge::link(
                module,
                caller,
                self.resume,
                self.receiver,
                &self.writes,
                self.loans,
                boundary,
            );
            #[cfg(target_arch = "aarch64")]
            {
                self.paired = pair::Paired::link(_arena, module, self, next);
            }
        }
    }

    #[cold]
    pub(super) fn reserve_successor(&mut self, index: u16, next: &Self) {
        // The exclusive end is only a candidate until a real edge exists.
        if self.edge.as_deref().is_none_or(|edge| edge.next_index != index) {
            return;
        }
        debug_assert_eq!(next.results.len(), 1);
        // Pair scratch may already cover a newly installed wider reader.
        // Account for its growth here so earlier entries also see that reader.
        #[cfg(target_arch = "aarch64")]
        if let Some(pair) = &self.paired {
            self.scratch_words = self.scratch_words.max(pair.words as u16);
        }
        self.scratch_words = self.scratch_words.max(next.scratch_words);
        self.scratch_views = self.scratch_views.max(next.scratch_views);
    }

    #[inline]
    fn admit(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        inputs: &ReaderInputs,
        ref_charged: bool,
    ) -> Option<Admission> {
        self.admit_from(
            state,
            caller,
            inputs,
            ref_charged,
            state.global_instruction_count,
        )
    }

    #[inline]
    fn admit_from(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        inputs: &ReaderInputs,
        ref_charged: bool,
        count: u64,
    ) -> Option<Admission> {
        let operations = self.operations.checked_sub(u32::from(ref_charged))?;
        let charged = count.checked_add(u64::from(operations))?;
        if self.frames > inputs.frames
            || self.room > inputs.registers
            || super::needs_exact_counter(charged)
            || !fits_unmetered(charged, self.segments, self.loops)
        {
            return None;
        }
        let reference = inputs.loan.reference;
        handlers::can_commit_readers(
            state,
            caller,
            self.receiver,
            &self.slots,
            reference,
        )
        .then_some(Admission { reference, charged })
    }

    #[inline(never)]
    fn invoke<'body>(
        &'body self,
        frame: ReaderFrame<'_>,
        body: &'body super::borrowed_calls::Body,
        returned: &mut u64,
        #[cfg(feature = "dispatch_samples")] physical: &mut super::NativeWindowReturns,
        #[cfg(all(feature = "dispatch_samples", target_arch = "aarch64"))]
        published: &mut ReaderPublications,
    ) -> InterpreterResult<bool> {
        let ReaderFrame { state, caller } = frame;
        let Some(loan) = handlers::borrowed_receiver(state, self.receiver) else {
            return Ok(false);
        };
        // A branch can enter at Call and bypass the apparent staging move.
        // Check the actual argument on every entry before resolving views.
        if let Some(arg) = self.staged
            && state.get_reg(arg).bits() != state.get_reg(self.receiver).bits()
        {
            return Ok(false);
        }
        let inputs = ReaderInputs {
            loan,
            frames: state.call_stack.frame_room(),
            registers: state.registers.frame_room(),
        };
        let Some(first) = self.admit(state, caller, &inputs, true) else {
            return Ok(false);
        };
        let reference = first.reference;
        // Most readers share a single layout. Initialize only the live
        // layout windows. Their offsets match those used by the emitter.
        const EMPTY: [JitArrayView; MAX_VIEWS] = [JitArrayView {
            data: std::ptr::null_mut(),
            len: 0,
        }; MAX_VIEWS];
        let mut storage = [std::mem::MaybeUninit::uninit(); MAX_VIEWS];
        // The cold linker propagates sizes, never values. Only the first
        // window may resolve fields before a scalar edge is committed.
        let width = usize::from(self.scratch_views);
        let views = storage[..width].write_copy_of_slice(&EMPTY[..width]);
        let slots = self.views.slots;
        if !self.views.resolve(state, reference, &mut views[..slots]) {
            return Ok(false);
        }
        const LIMIT: usize = STACK_REG_WINDOW + MAX_READERS;
        let mut words = [std::mem::MaybeUninit::<i64>::uninit(); LIMIT];
        let len = self.window.slots(self.results.len());
        let width = usize::from(self.scratch_words);
        let scratch = words[..width].write_copy_of_slice(&[0; LIMIT][..width]);
        #[allow(unused_mut)]
        let mut current = self;
        #[cfg(target_arch = "aarch64")]
        if let Some(pair) = &self.paired {
            match pair.invoke(
                self,
                body,
                state,
                caller,
                &inputs,
                &first,
                views,
                scratch,
                returned,
                #[cfg(feature = "dispatch_samples")]
                physical,
                #[cfg(feature = "dispatch_samples")]
                published,
            )? {
                pair::Attempt::Separate => {}
                pair::Attempt::Resume(progress) => return Ok(progress),
                pair::Attempt::Completed(next) => current = next,
            }
        }
        if *returned == 0
            && !self.invoke_window(
                state,
                caller,
                &first,
                &views[..slots],
                &mut scratch[..len],
                returned,
                #[cfg(feature = "dispatch_samples")]
                physical,
            )?
        {
            return Ok(false);
        }
        // A fused head publishes one window but spends one reader per
        // child. Every successor is unary and has its own admission.
        let limit = 1 + MAX_READERS - self.results.len();
        let base = state.reg_base();
        for _ in *returned as usize..limit {
            let Some(edge) = current.edge.as_deref() else {
                break;
            };
            let Some(next) = body.native_at(edge.next_pc, edge.next_index) else {
                break;
            };
            if edge
                .commit(state, caller, self.receiver, reference)
                .is_none()
            {
                break;
            }
            // A committed edge leaves the next Ref unpaid. No dispatch,
            // frame change, native cell or writable view can intervene.
            debug_assert!(handlers::can_group_readers(state, caller));
            if state.reg_base() != base
                || state.pc() != edge.next_pc
                || live_allowance(state, state.config.max_instructions).is_some()
            {
                break;
            }
            // The old loan is a local proof, never a cache entry. Keep a
            // debug cross-check against fresh resolution if the edge
            // language or its allowed side effects change in the future.
            debug_assert_eq!(next.receiver, self.receiver);
            debug_assert!(
                handlers::borrowed_receiver(state, next.receiver)
                    .is_some_and(|loan| inputs.loan.same_binding(&loan))
            );
            let Some(admission) = next.admit(state, caller, &inputs, false) else {
                break;
            };
            let window_views = &mut views[..next.views.slots];
            // Compare to the immediate predecessor. A shorter view may
            // separate longer layouts with entirely different suffixes.
            let prefix = current.views.slots;
            if prefix < next.views.slots {
                let checks = next.views.windows[0].checks.as_slice();
                if !handlers::jit_views::resolve_reader_views(
                    state,
                    base,
                    Some(admission.reference),
                    0,
                    &checks[prefix..],
                    window_views,
                ) {
                    break;
                }
            }
            #[cfg(test)]
            current
                .transfer_attempts
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            // The view placeholder is the sole incoming register. All other
            // slots are defined before use, as in both native group emitters.
            scratch[0] = 0;
            if !next.invoke_window(
                state,
                caller,
                &admission,
                window_views,
                &mut scratch[..next.window.registers()],
                returned,
                #[cfg(feature = "dispatch_samples")]
                physical,
            )? {
                break;
            }
            current = next;
        }
        Ok(true)
    }

    fn invoke_window(
        &self,
        state: &mut InterpreterState,
        _caller: FunctionId,
        admission: &Admission,
        views: &[JitArrayView],
        window: &mut [i64],
        returned: &mut u64,
        #[cfg(feature = "dispatch_samples")] physical: &mut super::NativeWindowReturns,
    ) -> InterpreterResult<bool> {
        debug_assert_eq!(window.len(), self.window.slots(self.results.len()));
        let exit = run_counted_window(
            self.entry,
            window,
            NativeViews::Fixed(views),
            NATIVE_FUEL,
            &mut 0,
            #[cfg(feature = "dispatch_samples")]
            &mut physical.readers,
        )?;
        Ok(self.publish_window(state, _caller, admission, window, returned, exit))
    }

    #[inline]
    fn publish_window(
        &self,
        state: &mut InterpreterState,
        _caller: FunctionId,
        admission: &Admission,
        window: &[i64],
        returned: &mut u64,
        exit: super::WindowExit,
    ) -> bool {
        // The internal loan is only for validation. A guest Mov must leave
        // an exact copy of its source, without creating a guest reference.
        let carrier = if self.staged.is_some() {
            state.get_reg(self.receiver)
        } else {
            admission.reference
        };
        let charged = admission.charged;
        if exit.status != STATUS_NORMAL_RETURN {
            return false;
        }
        // A unary entry returns directly. A multi-result group stages
        // every return atomically before a scalar edge can read any of them.
        let single;
        let mut group;
        let values: &[Value] = if let [rep] = self.results.as_slice() {
            let Some(result) = scalar_result(*rep, exit.value) else {
                return false;
            };
            single = [carrier, result];
            &single
        } else {
            group = [Value::unit(); MAX_READERS + 1];
            group[0] = carrier;
            let results = &window[self.window.registers()..];
            for (i, (&rep, &raw)) in self.results.iter().zip(results).enumerate() {
                let Some(value) = scalar_result(rep, raw) else {
                    return false;
                };
                group[i + 1] = value;
            }
            &group
        };
        // No observation, suspension, native cells, or autodiff is active.
        // Normal register writes cannot advance a slot generation here.
        let base = state.reg_base();
        for &(reg, value) in &self.writes {
            state.registers.set(base, reg, values[usize::from(value)]);
        }
        state.cbgr_deref_source = None;
        let refs = &mut state.stats.cbgr_stats.tier0_refs;
        *refs = refs.wrapping_add(u64::from(self.loans));
        state.global_instruction_count = charged + exit.consumed(NATIVE_FUEL);
        state.call_stack.set_pc(self.resume);
        *returned += 1;
        #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
        if self.results.len() == 1 {
            state.heap.census_direct_exit(
                Some(_caller),
                self.resume,
                self.callee,
                "jit_reader_return",
            );
        } else {
            state.heap.census_direct_exit(
                Some(_caller),
                self.resume,
                _caller,
                "jit_shared_readers",
            );
        }
        true
    }
}

pub(crate) fn execute(
    state: &mut InterpreterState,
    caller: FunctionId,
    pc: u32,
) -> InterpreterResult<bool> {
    // Between this image-bound probe and take, all guards borrow state
    // immutably. Taking the same cache rechecks policy and CBGR capture.
    let Some(route) = state.active_baseline_jit().and_then(|cache| {
        cache.borrowed_route(&state.module, caller, pc, |operand| {
            handlers::borrowed_site_present(state, caller, operand)
        })
    }) else {
        return Ok(false);
    };
    let Some(frame) = ReaderFrame::open(state, caller) else {
        return Ok(false);
    };
    let Some(mut cache) = frame.state.take_active_baseline_jit() else {
        return Ok(false);
    };
    let result = cache.run_readers(frame, pc, route);
    state.baseline_jit = Some(cache);
    result
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_views.rs"]
mod tests;
