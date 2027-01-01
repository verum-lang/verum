//! Two read-only guest calls separated by a single proved conditional.
//! A normal first return always commits, even on a side exit in the second.
use super::*;
use crate::instruction::{CompareOp, Opcode, UnaryFloatOp};
use core::ffi::c_void;
use verum_common::Maybe;

#[derive(Clone, Copy)]
pub(crate) enum GateOp {
    Input,
    Unit,
    Float(u64),
    Binary(Opcode, u8, u8),
    Unary(UnaryFloatOp, u8),
    Compare(CompareOp, u8, u8),
}
pub(crate) struct PairGate {
    pub(crate) ops: List<GateOp>,
    pub(crate) test: u8,
    pub(crate) required: bool,
    pub(crate) suffix: bool,
}

#[cfg(target_arch = "aarch64")]
pub(super) struct Paired {
    entry: usize,
    start: usize,
    pub(super) words: usize,
    #[cfg(test)]
    resolutions: std::sync::atomic::AtomicU64,
    #[cfg(test)]
    invocations: std::sync::atomic::AtomicU64,
}

// The mutable table is borrowed for exactly one synchronous invocation.
// No entry in the code cache contains a VM pointer or resolved view.
pub(in crate::jit) struct Suffix<'a> {
    state: &'a InterpreterState,
    reference: Value,
    checks: &'a [VerifiedArrayViewParam],
    // Derive one pointer to the descriptor table. The resolver reborrows
    // that pointer only between calls. Keeping a second &mut table here
    // would invalidate the first child's base pointer before B could use it.
    views: *mut [JitArrayView],
    #[cfg(test)]
    resolutions: &'a std::sync::atomic::AtomicU64,
}

impl Suffix<'_> {
    pub(in crate::jit) fn table(&mut self) -> *mut JitArrayView {
        self.views.cast::<JitArrayView>()
    }
}

// SAFETY: only a pair with a nonempty suffix performs this call. Both
// children have a null context. The first has returned, the second cannot
// start until this exclusive descriptor update succeeds.
pub(in crate::jit) unsafe extern "C" fn resolve_suffix(ptr: *mut c_void) -> u32 {
    // SAFETY: run_counted_window supplied this live, invocation-local Suffix.
    let Some(ctx) = (unsafe { ptr.cast::<Suffix<'_>>().as_mut() }) else {
        return 0;
    };
    #[cfg(test)]
    ctx.resolutions
        .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    // SAFETY: the descriptor slice remains initialized in the parent
    // invocation. A has returned and no child can access it during this call.
    let views = unsafe { &mut *ctx.views };
    u32::from(handlers::jit_views::resolve_reader_views(
        ctx.state,
        ctx.state.reg_base(),
        Some(ctx.reference),
        0,
        ctx.checks,
        views,
    ))
}

#[cfg(target_arch = "aarch64")]
impl Paired {
    #[cold]
    pub(super) fn link(
        arena: &mut super::super::ExecCodeArena,
        module: &crate::module::VbcModule,
        a: &Group,
        b: &Group,
    ) -> Maybe<Self> {
        if a.results.as_slice() != [ValueRep::UnboxedF64] {
            return None;
        }
        let edge = a.edge.as_deref()?;
        let mut gate = edge.pair_gate(module)?;
        gate.suffix = !b.views.checked_suffix(&a.views)?.is_empty();
        let window = ReaderWindow(a.window.0.max(b.window.0));
        let start = window.registers();
        let words = start.checked_add(4 + gate.ops.len())?;
        if words > STACK_REG_WINDOW + MAX_READERS {
            return None;
        }
        let children = [a, b].map(|g| Reader {
            entry_ptr: g.entry,
            view_start: 0,
        });
        let bytes = super::super::aarch64::emit_reader_pair(&children, window, &gate).ok()?;
        let entry = arena.allocate(bytes.as_slice()).ok()?.as_ptr() as usize;
        Some(Self {
            entry,
            start,
            words,
            #[cfg(test)]
            resolutions: Default::default(),
            #[cfg(test)]
            invocations: Default::default(),
        })
    }
}

#[cfg(target_arch = "aarch64")]
pub(super) enum Attempt<'a> {
    Separate,
    Resume(bool),
    Completed(&'a Group),
}

#[cfg(target_arch = "aarch64")]
impl Paired {
    // Before the guard, B is only an upper bound on depth, register demand
    // and fuel. Resolving a new field here would make an untaken arm visible.
    fn eligible<'a>(
        &self,
        a: &'a Group,
        body: &'a super::super::borrowed_calls::Body,
        state: &InterpreterState,
        caller: FunctionId,
        inputs: &ReaderInputs,
        first: &Admission,
    ) -> Maybe<(&'a handlers::ReaderEdge, &'a Group, u64)> {
        let edge = a.edge.as_deref()?;
        let next = body.native_at(edge.next_pc, edge.next_index)?;
        let high = edge.native_due(
            state,
            caller,
            a.receiver,
            first.reference,
            first.charged.checked_add(NATIVE_FUEL)?,
        )?;
        // Reserve the limit, never an amount to charge. The actual number
        // of A's backedges is unknown until the wrapper returns.
        let ceiling = next.admit_from(state, caller, inputs, false, high)?.charged;
        Some((edge, next, ceiling))
    }

    #[inline(never)]
    pub(super) fn invoke<'a>(
        &self,
        a: &'a Group,
        body: &'a super::super::borrowed_calls::Body,
        state: &mut InterpreterState,
        caller: FunctionId,
        inputs: &ReaderInputs,
        first: &Admission,
        views: &mut [JitArrayView],
        scratch: &mut [i64],
        returned: &mut u64,
        #[cfg(feature = "dispatch_samples")] physical: &mut super::super::NativeWindowReturns,
        #[cfg(feature = "dispatch_samples")] published: &mut ReaderPublications,
    ) -> InterpreterResult<Attempt<'a>> {
        let Some((edge, b, ceiling)) = self.eligible(a, body, state, caller, inputs, first) else {
            return Ok(Attempt::Separate);
        };
        let checks = b.views.windows[0].checks.as_slice();
        let tail = &checks[a.views.slots.min(b.views.slots)..];
        let len = a.views.slots.max(b.views.slots);
        let mut suffix = Suffix {
            state,
            reference: first.reference,
            checks: tail,
            views: std::ptr::from_mut(&mut views[..len]),
            #[cfg(test)]
            resolutions: &self.resolutions,
        };
        #[cfg(test)]
        self.invocations
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut exit = run_counted_window(
            self.entry,
            &mut scratch[..self.words],
            NativeViews::Reader(&mut suffix),
            NATIVE_FUEL,
            &mut 0,
            #[cfg(feature = "dispatch_samples")]
            &mut physical.pairs,
        )?;
        let raw = &scratch[self.start..self.words];
        let phase = raw[0];
        if phase == 0 {
            return Ok(Attempt::Resume(false));
        }
        // A retired normally. B has a separate fuel cell and may have
        // reported a fault or never started. Neither case can replay A.
        let first_exit = super::super::WindowExit {
            status: STATUS_NORMAL_RETURN,
            value: raw[1],
            vbc_pc: 0,
            remaining_fuel: raw[2] as u64,
        };
        if !a.publish_window(state, caller, first, &[], returned, first_exit) {
            return Ok(Attempt::Resume(false));
        }
        #[cfg(feature = "dispatch_samples")]
        {
            published.pair_first = published.pair_first.saturating_add(1);
        }
        if phase == 1
            || edge
                .commit_values(state, caller, a.receiver, first.reference, Some(&raw[4..]))
                .is_none()
            || phase != 2
        {
            return Ok(Attempt::Resume(true));
        }
        if state.pc() != edge.next_pc
            || live_allowance(state, state.config.max_instructions).is_some()
        {
            return Ok(Attempt::Resume(true));
        }
        // Both children are read-only. The suffix can only inspect &state.
        // A's writes and all edge writes (including each retirement) were
        // independently admitted against every sealed slot and exclude the
        // receiver. commit_values also excludes a pending or watched branch.
        // Thus the same frame, binding and B permissions still hold here.
        // B's admission at the upper count covers any smaller count. Its
        // Ref is unpaid, so charge every wire operation at the actual edge.
        let Some(charged) = state
            .global_instruction_count
            .checked_add(u64::from(b.operations))
            .filter(|&n| n <= ceiling)
        else {
            return Ok(Attempt::Resume(true));
        };
        let second = Admission {
            reference: first.reference,
            charged,
        };
        debug_assert!(
            handlers::borrowed_receiver(state, b.receiver)
                .is_some_and(|loan| inputs.loan.same_binding(&loan))
        );
        debug_assert!(
            b.admit(state, caller, inputs, false)
                .is_some_and(|fresh| fresh.charged == charged
                    && fresh.reference.bits() == second.reference.bits())
        );
        #[cfg(test)]
        a.transfer_attempts
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        exit.value = raw[3];
        if b.publish_window(state, caller, &second, &[], returned, exit) {
            #[cfg(feature = "dispatch_samples")]
            {
                published.pair_second = published.pair_second.saturating_add(1);
            }
            Ok(Attempt::Completed(b))
        } else {
            Ok(Attempt::Resume(true))
        }
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
impl Group {
    pub(in crate::jit) fn suffix_attempts(&self) -> u64 {
        self.paired.as_ref().map_or(0, |p| {
            p.resolutions.load(std::sync::atomic::Ordering::Relaxed)
        })
    }
    pub(in crate::jit) fn paired_attempts(&self) -> u64 {
        self.paired.as_ref().map_or(0, |p| {
            p.invocations.load(std::sync::atomic::Ordering::Relaxed)
        })
    }
}
