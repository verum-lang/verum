//! Link a straight-line sequence of verified readers into one native entry.
//!
//! None of the children can publish a write, call the runtime, or depend on
//! an earlier result. Only the common receiver and this invocation's view
//! table are live on entry. A side exit discards the scratch window, leaving
//! dispatch at its already charged Ref. On success publish the final binding
//! of every destination, including surviving loans and temporaries.
use super::{
    FunctionId, InterpreterResult, InterpreterState, JitArrayView, JitCache, List, MAX_JIT_VIEWS,
    NATIVE_FUEL, NativeViews, Reg, STACK_REG_WINDOW, STATUS_NORMAL_RETURN, Value, ValueRep,
    VerifiedArrayViewParam,
    borrowed_calls::{BorrowedRoute, Operation},
    fits_unmetered, live_allowance, run_native_window,
};
use crate::interpreter::dispatch_table::handlers;
use crate::value::{MAX_SMALL_INT, MIN_SMALL_INT};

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
    resume: u32,
    operations: u32,
    frames: usize,
    room: usize,
    window: ReaderWindow,
    segments: u64,
    loops: bool,
    // Includes a possible outgoing loan. That call has no native result.
    loans: u8,
    views: ViewPlan,
    results: List<ValueRep>,
    // 0 = shared loan, 1.. = one-based result in native order.
    writes: List<(Reg, u8)>,
    edge: Option<verum_common::Heap<handlers::ReaderEdge>>,
    #[cfg(test)]
    pub(super) transfer_attempts: std::sync::atomic::AtomicU64,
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
    /// adds no transfer. A declined or faulting second window adds none.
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
        let reference = handlers::borrowed_receiver(state, sequence.receiver)?.reference;
        let mut group = Group {
            entry: 0,
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            callee: caller,
            receiver: sequence.receiver,
            resume: sequence.resume_pc(sequence.len())?,
            operations: u32::try_from(sequence.len()).ok()?,
            frames: 0,
            room: 0,
            window: ReaderWindow(1),
            segments: 0,
            loops: false,
            loans: 0,
            views: ViewPlan::default(),
            results: List::new(),
            writes: List::new(),
            edge: None,
            #[cfg(test)]
            transfer_attempts: Default::default(),
        };
        let mut readers = List::new();
        let mut layouts: [&[VerifiedArrayViewParam]; MAX_READERS] = [&[]; MAX_READERS];
        let mut bindings = [None; STACK_REG_WINDOW];
        let mut refs = 0;
        for i in 0..sequence.len() {
            let step = sequence.step(i)?;
            let (dst, binding) = match step.operation {
                Operation::Ref { dst } => {
                    refs += 1;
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
                        || bindings[usize::from(argument.0)] != Some(0)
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
                        reference,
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
        if refs != readers.len() + usize::from(sequence.prepares_call) || readers.is_empty() {
            return None;
        }
        group.loans = u8::try_from(refs).ok()?;
        group.views = ViewPlan::pack(&layouts[..readers.len()], readers.as_mut_slice())?;
        for (i, binding) in bindings.iter().enumerate() {
            if let Some(id) = binding {
                group.writes.push((Reg(i as u16), *id));
            }
        }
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
        let result = group.invoke(frame, body, &mut returned);
        #[cfg(feature = "dispatch_samples")]
        {
            // Only invoke_window increments returned, after publication.
            self.borrowed_window_transfers = self
                .borrowed_window_transfers
                .saturating_add(returned.saturating_sub(1));
        }
        if count > 1 && returned != 0 {
            self.borrowed_exits = self.borrowed_exits.saturating_add(1);
            self.borrowed_calls_count = self.borrowed_calls_count.saturating_add(count);
        }
        // The first reader is final even on an error in the second entry.
        self.exits.returned = self.exits.returned.saturating_add(returned);
        result
    }
}

/// One uninterrupted dispatch in a validated guest frame. The borrow
/// ends before the cache returns to dispatch, even on a failed transfer.
/// A fresh loan, room and fuel checks still belong to each reader.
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

struct Admission {
    loan: handlers::ReaderLoan,
    charged: u64,
}

impl Group {
    // Check the complete static layout at the one transition to a
    // ready pair. Retain neither the neighboring address nor a live view.
    #[cold]
    pub(super) fn link_edge(
        &mut self,
        module: &crate::module::VbcModule,
        caller: FunctionId,
        next: &Self,
        boundary: (u32, u16),
    ) {
        if self.loans == 1
            && self.results.len() == 1
            && self.receiver == next.receiver
            && next.loans == 1
            && next.results.len() == 1
            && next.views.checked_suffix(&self.views).is_some()
        {
            self.edge = handlers::ReaderEdge::link(
                module,
                caller,
                self.resume,
                self.receiver,
                &self.writes,
                boundary,
            );
        }
    }

    #[inline]
    fn admit(
        &self,
        state: &InterpreterState,
        caller: FunctionId,
        ref_charged: bool,
    ) -> Option<Admission> {
        let operations = self.operations.checked_sub(u32::from(ref_charged))?;
        let charged = state
            .global_instruction_count
            .checked_add(u64::from(operations))?;
        if !state.call_stack.can_push_frames(self.frames)
            || self.room > state.registers.frame_room()
            || super::needs_exact_counter(charged)
            || !fits_unmetered(charged, self.segments, self.loops)
        {
            return None;
        }
        let loan = handlers::borrowed_receiver(state, self.receiver)?;
        handlers::can_commit_readers(
            state,
            caller,
            self.receiver,
            self.writes.as_slice(),
            loan.reference,
        )
        .then_some(Admission { loan, charged })
    }

    #[inline(never)]
    fn invoke(
        &self,
        frame: ReaderFrame<'_>,
        body: &super::borrowed_calls::Body,
        returned: &mut u64,
    ) -> InterpreterResult<bool> {
        let ReaderFrame { state, caller } = frame;
        let Some(first) = self.admit(state, caller, true) else {
            return Ok(false);
        };
        let reference = first.loan.reference;
        // Most readers share a single layout. Initialize only the live
        // layout windows. Their offsets match those used by the emitter.
        const EMPTY: [JitArrayView; MAX_VIEWS] = [JitArrayView {
            data: std::ptr::null_mut(),
            len: 0,
        }; MAX_VIEWS];
        let mut storage = [std::mem::MaybeUninit::uninit(); MAX_VIEWS];
        // Shape only. Do not access any field belonging to the second
        // reader until its branch has committed and it has a fresh loan.
        let transfer = self.edge.as_deref().and_then(|edge| {
            let next = body.native_at(edge.next_pc, edge.next_index)?;
            Some((edge, next))
        });
        let slots = self.views.slots;
        let width = transfer.map_or(slots, |(_, next)| slots.max(next.views.slots));
        let views = storage[..width].write_copy_of_slice(&EMPTY[..width]);
        if !self.views.resolve(state, reference, &mut views[..slots])
            || !self.invoke_window(state, caller, &first, &views[..slots], returned)?
        {
            return Ok(false);
        }
        let Some((edge, next)) = transfer else {
            return Ok(true);
        };
        // A view table can survive only this one uninterrupted, closed
        // scalar edge. No resolution, linking or dispatch in the middle.
        let base = state.reg_base();
        if edge
            .commit(state, caller, self.receiver, reference)
            .is_none()
        {
            return Ok(true);
        }
        // From here on any declined second call resumes at its unpaid Ref.
        // Compare the two admission snapshots. The first precedes all
        // writes and the second follows the edge. Neither a matching slot
        // alone nor the pointer alone authorizes reusing a validated view.
        // Group::accepts excludes runtime calls and writable views. The
        // committed scalar edge requires direct registers and no watches,
        // and can only publish scalar slots, their drops, the PC and steps.
        // No dispatch, frame change or new native cell can intervene here.
        debug_assert!(handlers::can_group_readers(state, caller));
        if state.reg_base() == base
            && state.pc() == edge.next_pc
            && live_allowance(state, state.config.max_instructions).is_none()
            && let Some(second) = next.admit(state, caller, false)
            && first.loan.same_binding(&second.loan)
        {
            let views = &mut views[..next.views.slots];
            if slots < next.views.slots {
                // link_edge admitted a complete, unshifted window with
                // exactly the same descriptors up to the end of our table.
                let checks = next.views.windows[0].checks.as_slice();
                if !handlers::jit_views::resolve_reader_views(
                    state,
                    base,
                    Some(second.loan.reference),
                    0,
                    &checks[slots..],
                    views,
                ) {
                    return Ok(true);
                }
            }
            #[cfg(test)]
            self.transfer_attempts
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            next.invoke_window(state, caller, &second, views, returned)?;
        }
        Ok(true)
    }

    fn invoke_window(
        &self,
        state: &mut InterpreterState,
        _caller: FunctionId,
        admission: &Admission,
        views: &[JitArrayView],
        returned: &mut u64,
    ) -> InterpreterResult<bool> {
        let reference = admission.loan.reference;
        let charged = admission.charged;
        const LIMIT: usize = STACK_REG_WINDOW + MAX_READERS;
        let mut storage = [std::mem::MaybeUninit::<i64>::uninit(); LIMIT];
        let len = self.window.slots(self.results.len());
        let window = storage[..len].write_copy_of_slice(&[0; LIMIT][..len]);
        let exit = run_native_window(
            self.entry,
            window,
            NativeViews::Fixed(views),
            NATIVE_FUEL,
            &mut 0,
        )?;
        if exit.status != STATUS_NORMAL_RETURN {
            return Ok(false);
        }
        // Wide integer boxing may allocate or fail. Never speculate such a
        // conversion, even for an overwritten result. Replay it in wire order.
        let mut values = [Value::unit(); MAX_READERS + 1];
        values[0] = reference;
        let results = if self.results.len() == 1 {
            std::slice::from_ref(&exit.value)
        } else {
            &window[self.window.registers()..]
        };
        for (i, (&rep, &raw)) in self.results.iter().zip(results).enumerate() {
            values[i + 1] = match rep {
                ValueRep::UnboxedI64 if (MIN_SMALL_INT..=MAX_SMALL_INT).contains(&raw) => {
                    Value::from_i64(raw)
                }
                ValueRep::UnboxedBool => Value::from_bool(raw != 0),
                ValueRep::UnboxedF64 => Value::from_f64(f64::from_bits(raw as u64)),
                _ => return Ok(false),
            };
        }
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
        Ok(true)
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
