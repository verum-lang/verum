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
    segments: u64,
    loops: bool,
    // Includes a possible outgoing loan. That call has no native result.
    loans: u8,
    views: ViewPlan,
    results: List<ValueRep>,
    // 0 = shared loan, 1.. = one-based result in native order.
    writes: List<(Reg, u8)>,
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

    #[cold]
    fn link_readers(
        &mut self,
        state: &mut InterpreterState,
        caller: FunctionId,
        pc: u32,
    ) -> Option<()> {
        let sequence = self.borrowed_sequence(&state.module, caller, pc)?;
        let reference = handlers::borrowed_receiver(state, sequence.receiver)?;
        let mut group = Group {
            entry: 0,
            #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
            callee: caller,
            receiver: sequence.receiver,
            resume: sequence.resume_pc(sequence.len())?,
            operations: u32::try_from(sequence.len()).ok()?,
            frames: 0,
            room: 0,
            segments: 0,
            loops: false,
            loans: 0,
            views: ViewPlan::default(),
            results: List::new(),
            writes: List::new(),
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
            self.install_borrowed_group(caller, pc, group);
            return Some(());
        }
        #[cfg(target_arch = "aarch64")]
        let bytes = super::aarch64::emit_borrowed_group(readers.as_slice()).ok()?;
        #[cfg(target_arch = "x86_64")]
        let bytes = super::x86_64::emit_borrowed_group(readers.as_slice());
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        let bytes = List::<u8>::new();
        if bytes.is_empty() {
            return None;
        }
        group.entry = self.arena.allocate(bytes.as_slice()).ok()?.as_ptr() as usize;
        self.install_borrowed_group(caller, pc, group);
        Some(())
    }

    fn run_readers(
        &mut self,
        state: &mut InterpreterState,
        caller: FunctionId,
        pc: u32,
        route: BorrowedRoute,
    ) -> InterpreterResult<bool> {
        if route == BorrowedRoute::Prepare
            && (!self.prepare_borrowed_calls(&state.module, caller, pc)
                || !self.borrowed_group_can_link(caller, pc, |operand| {
                    handlers::borrowed_site_present(state, caller, operand)
                }))
        {
            return Ok(false);
        }
        let selected = match route {
            BorrowedRoute::Native(index) => self.borrowed_group_at(caller, pc, index),
            BorrowedRoute::Prepare | BorrowedRoute::Link => {
                self.link_readers(state, caller, pc)
                    .and_then(|()| self.borrowed_group(caller, pc))
            }
        };
        let Some(group) = selected else {
            return Ok(false);
        };
        let count = group.results.len() as u64;
        if !group.invoke(state, caller)? {
            return Ok(false);
        }
        #[cfg(all(feature = "heap_census", feature = "dispatch_samples"))]
        if count == 1 {
            state.heap.census_direct_exit(
                Some(caller),
                group.resume,
                group.callee,
                "jit_reader_return",
            );
        } else {
            state
                .heap
                .census_direct_exit(Some(caller), group.resume, caller, "jit_shared_readers");
        }
        if count > 1 {
            self.borrowed_exits = self.borrowed_exits.saturating_add(1);
            self.borrowed_calls_count = self.borrowed_calls_count.saturating_add(count);
        }
        self.exits.returned = self.exits.returned.saturating_add(1);
        Ok(true)
    }
}

impl Group {
    #[inline(never)]
    fn invoke(&self, state: &mut InterpreterState, caller: FunctionId) -> InterpreterResult<bool> {
        let charged = state
            .global_instruction_count
            .saturating_add(u64::from(self.operations - 1));
        if !state.call_stack.can_push_frames(self.frames)
            || self.room > state.registers.frame_room()
            // A later Call can require exact accounting even if the first Ref did not.
            || super::needs_exact_counter(charged)
            || !fits_unmetered(charged, self.segments, self.loops)
        {
            return Ok(false);
        }
        let Some(reference) = handlers::borrowed_receiver(state, self.receiver) else {
            return Ok(false);
        };
        if !handlers::can_commit_readers(
            state,
            caller,
            self.receiver,
            self.writes.as_slice(),
            reference,
        ) {
            return Ok(false);
        }
        // Most readers share a single layout. Initialize only the live
        // layout windows. Their offsets match those used by the emitter.
        const EMPTY: [JitArrayView; MAX_VIEWS] = [JitArrayView {
            data: std::ptr::null_mut(),
            len: 0,
        }; MAX_VIEWS];
        let mut storage = [std::mem::MaybeUninit::uninit(); MAX_VIEWS];
        let slots = self.views.slots;
        let views = storage[..slots].write_copy_of_slice(&EMPTY[..slots]);
        if !self.views.resolve(state, reference, views) {
            return Ok(false);
        }
        let mut window = [0i64; STACK_REG_WINDOW + MAX_READERS];
        let exit = run_native_window(
            self.entry,
            &mut window,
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
            &window[STACK_REG_WINDOW..STACK_REG_WINDOW + self.results.len()]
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
    if live_allowance(state, state.config.max_instructions).is_some()
        || !handlers::can_group_readers(state, caller)
    {
        return Ok(false);
    }
    let Some(mut cache) = state.take_active_baseline_jit() else {
        return Ok(false);
    };
    let result = cache.run_readers(state, caller, pc, route);
    state.baseline_jit = Some(cache);
    result
}

#[cfg(test)]
#[path = "../../tests/interpreter/jit_borrowed_views.rs"]
mod tests;
