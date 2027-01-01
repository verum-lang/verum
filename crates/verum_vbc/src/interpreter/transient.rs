//! A returned sum may die after a tag test or its last scalar extraction.
//! This is a proof about *both* frames, never a property of the opcode alone.
//! Plans cache only bytecode facts. The ordinary path retains a real object
//! and a last-use ticket. A stronger proof can instead retire a private slot
//! within one uninterrupted dispatch, without publishing an object.

#[cfg(feature = "heap_census")]
use super::heap::census::VariantRefusal as Refusal;

mod choice;
mod consumer;
mod deferred;
mod host;
pub(super) use host::Host;
mod observers;
pub(super) use consumer::appends::AppendPlan;
pub(super) use consumer::byte_views::{ViewPlan, executable as view_program};
pub(super) use consumer::detached::DetachedSlots;
pub(super) use consumer::handoff::ValueSite;
pub(super) use consumer::lists::{ListPlan, ReturnPlan};
pub(super) use consumer::record_calls::{MAX_RECORD_FIELDS, RecordPlan};
pub(super) use consumer::trim;
pub(super) use deferred::Deferred;
pub(super) use observers::ObserverAdmission;
#[cfg(test)]
pub(super) use observers::tests::with_observer;

use super::{
    dispatch_table::handlers::scalar_run::ProjectionEdge,
    heap::{OBJECT_HEADER_SIZE, Object},
    state::InterpreterState,
};
use crate::{
    bytecode::decode_instruction,
    drop_plan::{self, DropPlan},
    instruction::{Instruction, Reg},
    module::{FunctionId, VbcModule},
    types::{TypeId, TypeRef},
    value::Value,
};
use indexmap::IndexMap;
use std::{
    hash::Hash,
    num::NonZeroU16,
    sync::{Arc, Weak},
};
use verum_common::{List, Maybe};

/// Append-only for one admitted image. A ticket can keep its small index
/// across hash table growth. Both outcomes occupy a site until the image
/// changes, so a cold rejection never causes repeated proof work.
pub(super) struct ProofSlots<K, P, const LIMIT: usize> {
    facts: IndexMap<K, Maybe<P>>,
    // Only a prediction. Aliasing two hints cannot suppress a proof, and
    // replacing a hint cannot invalidate an outstanding return ticket.
    hints: List<u8>,
}

impl<K, P, const LIMIT: usize> Default for ProofSlots<K, P, LIMIT> {
    fn default() -> Self {
        const { assert!(LIMIT.is_power_of_two() && LIMIT <= u8::MAX as usize + 1) };
        Self {
            facts: IndexMap::new(),
            hints: List::new(),
        }
    }
}

impl<K: Eq + Hash, P, const LIMIT: usize> ProofSlots<K, P, LIMIT> {
    /// Read the hint installed by regular execution. This is a prediction,
    /// never identity or authority to elide a constructor.
    #[inline]
    fn predicted(&self, hint: u32, key: &K) -> Maybe<u8> {
        let bucket = hint as usize & (LIMIT - 1);
        let &slot = self.hints.get(bucket)?;
        let (saved, _) = self.facts.get_index(usize::from(slot))?;
        (saved == key).then_some(slot)
    }

    #[inline]
    pub(super) fn slot(
        &mut self,
        hint: u32,
        key: K,
        prove: impl FnOnce() -> Maybe<P>,
    ) -> Maybe<u8> {
        let bucket = hint as usize & (LIMIT - 1);
        if let Some(slot) = self.predicted(hint, &key) {
            return Some(slot);
        }
        let index = match self.facts.get_index_of(&key) {
            Some(index) => index,
            None if self.facts.len() < LIMIT => self.facts.insert_full(key, prove()).0,
            None => return None,
        };
        if self.hints.is_empty() {
            self.hints.resize(LIMIT, 0);
        }
        self.hints[bucket] = index as u8;
        Some(index as u8)
    }

    #[inline]
    pub(super) fn selected(&self, slot: u8) -> Maybe<(&K, &P)> {
        let (key, plan) = self.facts.get_index(usize::from(slot))?;
        Some((key, plan.as_ref()?))
    }
}

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
struct Site {
    producer: FunctionId,
    after_make: u32,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    arity: u32,
    caller: FunctionId,
    resume: u32,
    result: Reg,
}

impl Site {
    #[inline]
    fn hint(&self) -> u32 {
        self.caller.0.wrapping_mul(31) ^ self.resume ^ self.after_make.rotate_left(3)
    }
}

/// Caller-side bounds from the verified predecessor/successor walk.
/// Only used while linking a proof, never borrowed by a running frame.
pub(super) struct Cycle {
    pub header: usize,
    pub receiver: Reg,
    pub close: usize,
    pub leaders: List<usize>,
    pub exits: List<GuardedExit>,
}

/// The fallthrough returns from the caller. Only the taken edge can
/// continue the private iteration. Both PCs are instruction boundaries
/// from the original full-body walk, including its handler roots.
pub(super) struct GuardedExit {
    pub branch: usize,
    pub fallthrough: usize,
    pub continuation: usize,
}

/// A separate prospective graph. A failed method proof cannot install
/// either a regular projection or a partial linear read.
pub(super) struct MethodCycle {
    pub scope: Cycle,
    pub resumes: [u16; 2],
    pub skip_edge: Maybe<(u16, u16)>,
}

struct Plan {
    #[cfg(feature = "heap_census")]
    no_window: Refusal,
    // Only a static producer may be lent to a repeated cursor. A choice
    // has no fixed payload and its distance excludes the variable suffix.
    payload: Maybe<Reg>,
    choice: Maybe<choice::Choice>,
    after_use: u32,
    distance: u64,
    direct_operands: DirectOperands,
    methods: MethodGuards,
    absent_handler: Maybe<u16>,
    window: Maybe<Window>,
    observer: Maybe<observers::Edge>,
}

// Annotate a subset of the existing proof. Longer chains remain eligible
// for ordinary materialization and early release.
#[derive(Default)]
struct Window {
    copies: [Reg; 4],
    count: u8,
    retirement: Maybe<Reg>,
    condition: Reg,
    projection: Maybe<Reg>,
    edge: Maybe<ProjectionEdge>,
    numeric: Maybe<consumer::numeric::Prefix>,
    producer_slots: u16,
    caller_slots: u16,
}

pub(super) struct Candidate {
    // Plans and their site keys belong to the verified image. No dispatch
    // or image replacement can intervene before commit or materialization.
    slot: u8,
    // A scalar copied as one Value, including the original bits of a wide
    // integer or NaN. No reference or guest object may enter this slot.
    payload: Maybe<Value>,
    due: u64,
    base: u32,
}

#[derive(Clone, Copy)]
struct Ticket {
    proof: u8,
    bits: u64,
    generation: u32,
    epoch: u16,
    base: u32,
    caller: FunctionId,
    result: Reg,
    arity: u32,
    after_use: u32,
    due: u64,
    direct_operands: DirectOperands,
    methods: MethodGuards,
    absent_handler: Maybe<u16>,
}

// Resume PCs are strictly positive and fit in the bounded wire body.
// Record the obligations in program order, independent of DFS order.
#[derive(Clone, Copy, Default)]
struct MethodGuards {
    resumes: [u16; 2],
    deferred: bool,
    // These continuations need the actual borrowed source frame on every
    // visit. Neither a numeric selection nor an old cache entry suffices.
    borrowed_pair: bool,
    // Reserved for explicit positive-arity calls with an adjacent type
    // witness. Only a concrete, ordinary method frame can discharge one.
    witnessed: bool,
    // A plain method in an earlier lifetime could have exposed this slot.
    check_receiver: bool,
    // Wire PC immediately after branch operands and its proven destination.
    skip_edge: Maybe<(u16, u16)>,
    // Optional normal completion of the arm skipped by that branch.
    after_try: Maybe<NonZeroU16>,
    // The arm joined its bypass after replacing the owner with Unit.
    replaced_with_unit: bool,
}

impl MethodGuards {
    fn add(&mut self, resume: usize) -> Maybe<()> {
        let pc = NonZeroU16::new(resume.try_into().ok()?)?.get();
        self.resumes = match self.resumes {
            [0, 0] => [pc, 0],
            [first, 0] => [first.min(pc), first.max(pc)],
            _ => return None,
        };
        Some(())
    }

    fn last(self) -> Maybe<u16> {
        NonZeroU16::new(self.resumes[1].max(self.resumes[0])).map(NonZeroU16::get)
    }
}

// Move this proof out on *every* unbound method dispatch. Only the selected
// numeric frame or receiver-only scalar operation can return it. Fallback,
// redispatch and failure lose permission even on a later visit to this PC.
pub(super) struct Watch {
    slot: (u32, u16),
    ticket: Ticket,
}

// The operand PC follows the opcode, so zero cannot designate a call.
// Store a bounded set of obligations in the plan. No growth, no permission
// inferred from an earlier visit, and no lookup for a call-free continuation.
#[derive(Clone, Copy, Default)]
struct DirectOperands([Maybe<NonZeroU16>; 4]);

impl DirectOperands {
    fn add(&mut self, opcode: usize) -> Maybe<()> {
        let pc = NonZeroU16::new(opcode.checked_add(1)?.try_into().ok()?)?;
        let slot = self.0.iter_mut().find(|entry| entry.is_none())?;
        *slot = Some(pc);
        Some(())
    }

    #[inline]
    fn permitted(self, state: &InterpreterState, caller: FunctionId, operand_end: u32) -> bool {
        use super::dispatch_table::handlers::direct_calls::Sites;
        if self.0[0].is_none() {
            return true;
        }
        operand_end == u32::MAX
            && self
                .0
                .iter()
                .flatten()
                .all(|pc| Sites::reads_only_arguments(state, caller, pc.get()))
    }
}

#[derive(Default)]
pub(super) struct Sites {
    module: Weak<VbcModule>,
    verified: usize,
    active: bool,
    pub(super) host: Host,
    cache: ProofSlots<Site, Plan, 256>,
    // One bit per u8 proof slot. Negative entries retain the phase that
    // declined the proof without rerunning analysis on a cache hit.
    #[cfg(feature = "heap_census")]
    reached_consumer: [u64; 4],
    pending: Maybe<Ticket>,
    watching: Maybe<(u32, u16)>,
    pub(super) leaves: super::dispatch_table::handlers::scalar_leaf::Cache,
    pub(super) iterations: super::dispatch_table::handlers::iteration::Cache,
    pub(super) indexed_reads: super::dispatch_table::handlers::scalar_run::ReadCache,
    pub(super) numeric_loops: super::dispatch_table::handlers::scalar_run::LoopCache,
    #[cfg(feature = "portable_loops")]
    pub(super) portable: super::dispatch_table::handlers::portable::Cache,
    pub(super) float_regions: super::dispatch_table::handlers::scalar_run::FloatCache,
    pub(super) integer_regions: super::dispatch_table::handlers::scalar_run::IntegerCache,
    pub(super) typed: super::dispatch_table::handlers::typed_sites::Table,
    pub(super) growth: Maybe<super::dispatch_table::handlers::memory_collections::Growth>,
    pub(super) local_lists: super::dispatch_table::handlers::memory_collections::Locals,
}

impl Sites {
    pub(super) fn admit(&mut self, module: &Arc<VbcModule>, verified: usize) {
        self.cache = Default::default();
        #[cfg(feature = "heap_census")]
        {
            self.reached_consumer = [0; 4];
        }
        self.cancel();
        self.leaves = Default::default();
        self.iterations = Default::default();
        self.indexed_reads = Default::default();
        self.numeric_loops = Default::default();
        #[cfg(feature = "portable_loops")]
        {
            self.portable = Default::default();
        }
        self.float_regions = Default::default();
        self.integer_regions = Default::default();
        self.typed = Default::default();
        self.local_lists = Default::default();
        self.module = Arc::downgrade(module);
        self.verified = verified;
    }

    #[inline]
    pub(crate) fn has_active_local_borrows(&self, depth: usize) -> bool {
        self.local_lists.has_active_cleanup_for(depth)
    }

    pub(super) fn enter(&mut self, depth: usize, module: &Arc<VbcModule>) -> bool {
        let saved = self.active;
        self.cancel();
        self.local_lists.boundary(Some(depth));
        self.active = depth == 0 && !saved && self.module.as_ptr() == Arc::as_ptr(module);
        saved
    }

    pub(super) fn leave(&mut self, saved: bool) {
        self.cancel();
        self.local_lists.boundary(None);
        self.active = saved;
    }

    pub(super) fn cancel(&mut self) {
        self.pending = None;
        self.watching = None;
        self.growth = None;
    }

    /// A branch inside a lowered region must not bypass a discharge hook.
    #[inline]
    pub(super) fn observes_branch(&self) -> bool {
        self.watching.is_some()
    }

    pub(super) fn pending_projection(&self) -> bool {
        self.pending.is_some()
    }

    /// The slot whose actual value and generation a numeric call must
    /// preserve until its normal discharge check.
    #[inline]
    pub(super) fn watched_result(&self) -> Maybe<Reg> {
        self.watching?;
        Some(self.pending.as_ref()?.result)
    }

    #[inline]
    pub(super) fn take_watch(&mut self) -> Maybe<Watch> {
        let slot = self.watching.take()?;
        Some(Watch {
            slot,
            ticket: self.pending.take()?,
        })
    }

    fn plan_slot(&mut self, module: &VbcModule, site: Site) -> Maybe<u8> {
        if site.producer.0 as usize >= self.verified || site.caller.0 as usize >= self.verified {
            return None;
        }
        let hint = site.hint();
        #[cfg(feature = "heap_census")]
        let i = self.cache.facts.len();
        self.cache.slot(hint, site, || {
            prove(
                module,
                site,
                &mut self.indexed_reads,
                #[cfg(feature = "heap_census")]
                || self.reached_consumer[i / 64] |= 1 << (i % 64),
            )
        })
    }

    #[inline]
    fn selected(&self, slot: u8) -> Maybe<(&Site, &Plan)> {
        self.cache.selected(slot)
    }
}

pub(super) fn verified_entry(state: &InterpreterState, function: FunctionId) -> bool {
    state.transient.active && verified_operands(state, function)
}

/// Only the returned-array mechanism may issue fresh tickets above a
/// retained host frame. General transient entry remains disabled there.
pub(super) fn verified_return(state: &InterpreterState, function: FunctionId) -> bool {
    (state.transient.active
        || (state.transient.host.floor().is_some()
            && state.config.cbgr_enabled
            && state.pending_drops.is_empty()
            && state.pending_deref_receiver.is_none()
            && state.pending_call_witness.is_none()))
        && verified_operands(state, function)
}

/// A nested dispatcher may read immutable declaration facts even while
/// transient ownership tickets are suspended. Never use this to retire a value.
pub(super) fn verified_operands(state: &InterpreterState, function: FunctionId) -> bool {
    (function.0 as usize) < state.transient.verified && unobserved(state)
}

fn eligible(state: &InterpreterState) -> bool {
    state.transient.active && unobserved(state)
}

fn unobserved(state: &InterpreterState) -> bool {
    state.registers.direct_access()
        && !state.grad_recording
        && state.scalar_recording.is_none()
        && state.current_generator.is_none()
        && state.awaiting_task.is_none()
        && state.executing_task.is_none()
        && state.current_exception.is_none()
        && state.cbgr_diagnostics.is_none()
        && state.gpu_thread_ctx.is_none()
        && state.transient.module.as_ptr() == Arc::as_ptr(&state.module)
}

/// MakeVariantTyped has validated its descriptor, tag and arity. No ticket
/// is issued or cancelled until the operation succeeds.
pub(super) fn prepare(
    state: &mut InterpreterState,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    arity: u32,
    read: impl Fn(&InterpreterState, Reg) -> Value,
) -> Maybe<Candidate> {
    #[cfg(feature = "heap_census")]
    state.heap.variant_begin();
    if arity > 1 || !(eligible(state) || Deferred::glue_owner(state, 1)) {
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(if arity > 1 {
            Refusal::Arity
        } else {
            Refusal::Ineligible
        });
        return None;
    }
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(Refusal::MissingFrame);
    let (Some(frame), Some(parent)) = (state.call_stack.current(), state.call_stack.parent())
    else {
        return None;
    };
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(Refusal::FrameShape);
    if frame.caller_base != parent.reg_base
        || frame.return_reg.0 >= parent.reg_count
        || parent.reg_base.checked_add(u32::from(parent.reg_count)) != Some(frame.reg_base)
    {
        return None;
    }
    let key = Site {
        producer: frame.function,
        after_make: frame.pc,
        dst,
        owner,
        tag,
        arity,
        caller: parent.function,
        resume: frame.return_pc,
        result: frame.return_reg,
    };
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(
        if key.producer.0 as usize >= state.transient.verified
            || key.caller.0 as usize >= state.transient.verified
        {
            Refusal::Unverified
        } else {
            Refusal::PlanCapacity
        },
    );
    let slot = state.transient.plan_slot(&state.module, key)?;
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(
        if state.transient.reached_consumer[usize::from(slot) / 64] & (1 << (slot % 64)) != 0 {
            Refusal::UnsupportedConsumer
        } else {
            Refusal::UnsupportedProducer
        },
    );
    let (_, plan) = state.transient.selected(slot)?;
    if !state.transient.active && (!plan.methods.witnessed || plan.window.is_some()) {
        return None;
    }
    #[cfg(feature = "heap_census")]
    state.heap.variant_plan(
        plan.methods.resumes,
        plan.methods.skip_edge,
        plan.methods.deferred,
        plan.window.as_ref().is_some_and(|w| w.numeric.is_some()),
        plan.after_use,
    );
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(Refusal::BorrowedReceiver);
    if plan.methods.check_receiver && state.call_stack.parent_receiver_may_be_borrowed(key.result) {
        return None;
    }
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(Refusal::Handler);
    if let Some(pc) = plan.absent_handler
        && !state.exception_handlers.excludes_target(
            &state.call_stack,
            state.call_stack.depth().checked_sub(1)?,
            pc,
        )
    {
        return None;
    }
    // The producer may still hold the latest version in a private scalar
    // binding. Use the same value for admission and for the caller's read.
    let (source, distance) = if let Some(choice) = &plan.choice {
        // A lowered producer may still hold the condition and either
        // operand in private bindings. Read every input through its view.
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::Projection);
        let (source, steps) = choice.select(|reg| {
            (reg.0 < frame.reg_count).then(|| read(state, reg))
        })?;
        (Some(source), plan.distance.checked_add(steps)?)
    } else {
        (plan.payload, plan.distance)
    };
    let payload = if let Some(src) = source {
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::PayloadRegister);
        if src.0 >= frame.reg_count {
            return None;
        }
        let value = read(state, src);
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::PayloadKind);
        if !(value.is_int()
            || value.is_bool()
            || value.is_float()
            || value.is_unit()
            || value.is_nan_float())
        {
            return None;
        }
        Some(value)
    } else {
        None
    };
    #[cfg(feature = "heap_census")]
    state.heap.variant_guard(Refusal::DueOverflow);
    Some(Candidate {
        slot,
        payload,
        due: state.global_instruction_count.checked_add(distance)?,
        base: parent.reg_base,
    })
}

pub(super) fn produced(state: &mut InterpreterState, object: &Object, candidate: Maybe<Candidate>) {
    state.transient.cancel();
    let Some(Candidate {
        slot, due, base, ..
    }) = candidate
    else {
        return;
    };
    let Some((site, plan)) = state.transient.selected(slot) else {
        return;
    };
    state.transient.pending = Some(Ticket {
        proof: slot,
        bits: state.get_reg(site.dst).to_bits(),
        generation: object.generation(),
        epoch: object.epoch(),
        base,
        caller: site.caller,
        result: site.result,
        arity: site.arity,
        after_use: plan.after_use,
        due,
        direct_operands: plan.direct_operands,
        methods: plan.methods,
        absent_handler: plan.absent_handler,
    });
}

/// A committed window keeps the register bits of the real vacancy private
/// to the departing frame. They are never dereferenced or returned.
pub(super) struct Committed {
    pub bits: Value,
    pub copies: [Reg; 4],
    pub count: u8,
    pub retirement: Maybe<Reg>,
    pub condition: Reg,
    pub projection: Maybe<(Reg, Value)>,
    pub edge: Maybe<ProjectionEdge>,
    pub end: u32,
    pub due: u64,
}

/// Immutable evidence for consecutive invocations of one bound method.
/// Only valid within the uninterrupted cycle that checked its call ABI.
/// Carries neither a receiver nor a borrowed VM address across invocations.
pub(super) struct RepeatedReturn {
    slot: u8,
    pub payload: Reg,
    pub distance: u64,
    pub paths: Maybe<[u16; 2]>,
}

/// The terminal constructor has its own proof and no payload slot. Its
/// window consumes IsVar only. The caller still executes the branch.
pub(super) struct TerminalReturn {
    slot: u8,
    pub distance: u64,
}

/// Only the selected, uninterrupted method edge can substitute for the
/// physical frame checks in Candidate::commit. Keep the caller's live
/// borrow and handler checks for both kinds of producer.
fn link_return<'a, const PAYLOAD: bool>(
    state: &'a mut InterpreterState,
    call: &super::bound_cache::prefix::Plan,
    after_make: u32,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    width: u16,
) -> Maybe<(u8, &'a Plan)> {
    let key = return_key::<PAYLOAD>(state, call, after_make, dst, owner, tag)?;
    let slot = state.transient.plan_slot(&state.module, key)?;
    let (plan, slots) = checked_frame::<PAYLOAD>(state, call, slot)?;
    checked_return::<PAYLOAD>(plan, width, slots)?;
    Some((slot, plan))
}

#[inline]
fn return_key<const PAYLOAD: bool>(
    state: &InterpreterState,
    call: &super::bound_cache::prefix::Plan,
    after_make: u32,
    dst: Reg,
    owner: TypeId,
    tag: u32,
) -> Maybe<Site> {
    let parent = state.call_stack.current()?;
    Some(Site {
        producer: call.target,
        after_make,
        dst,
        owner,
        tag,
        arity: u32::from(PAYLOAD),
        caller: parent.function,
        resume: call.resume,
        result: call.dst,
    })
}

pub(super) struct WarmReturn {
    pub copies: [Reg; 4],
    pub count: u8,
    pub payload: Maybe<Reg>,
    pub projection: Maybe<Reg>,
    pub retirement: Maybe<Reg>,
    pub condition: Reg,
    pub distance: u64,
    pub end: u32,
    pub edge: Maybe<ProjectionEdge>,
}

/// Unlike link_return, the New preflight cannot fill an empty
/// slot. A miss must leave the ordinary linking order untouched.
pub(super) fn warm_return<const PAYLOAD: bool>(
    state: &InterpreterState,
    call: &super::bound_cache::prefix::Plan,
    after_make: u32,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    landing: u32,
) -> Maybe<WarmReturn> {
    let key = return_key::<PAYLOAD>(state, call, after_make, dst, owner, tag)?;
    let cache = &state.transient.cache;
    let slot = cache
        .predicted(key.hint(), &key)
        .or_else(|| cache.facts.get_index_of(&key)?.try_into().ok())?;
    let (plan, slots) = checked_frame::<PAYLOAD>(state, call, slot)?;
    let result = if PAYLOAD && plan.methods.last().is_some() {
        plan.observer?.closed_return(state, plan, call.registers, slots)?
    } else {
        let w = checked_return::<PAYLOAD>(plan, call.registers, slots)?;
        WarmReturn {
            copies: w.copies,
            count: w.count,
            payload: plan.payload,
            projection: w.projection,
            retirement: w.retirement,
            condition: w.condition,
            distance: plan.distance,
            end: plan.after_use,
            edge: w.edge,
        }
    };
    // The projected TryBegin is not on the real handler stack yet.
    // It must not activate an excluded edge of this particular use proof.
    if !plan.direct_operands.permitted(state, key.caller, u32::MAX)
        || plan.absent_handler.map(u32::from) == Some(landing)
        || result.edge.is_some() != PAYLOAD
        || result.copies
            .get(..usize::from(result.count))?
            .iter()
            .any(|r| r.0 >= call.registers)
        || result.retirement.is_some_and(|r| r.0 >= call.registers)
        || result.condition.0 >= slots
        || result.projection.is_some_and(|r| r.0 >= slots)
    {
        return None;
    }
    Some(result)
}

#[inline]
fn checked_return<const PAYLOAD: bool>(
    plan: &Plan,
    width: u16,
    slots: u16,
) -> Maybe<&Window> {
    let w = plan.window.as_ref()?;
    (w.producer_slots == width
        && w.caller_slots == slots
        && w.projection.is_some() == PAYLOAD
        && w.numeric.is_none())
        .then_some(w)
}

#[inline]
fn checked_frame<'a, const PAYLOAD: bool>(
    state: &'a InterpreterState,
    call: &super::bound_cache::prefix::Plan,
    slot: u8,
) -> Maybe<(&'a Plan, u16)> {
    let parent = state.call_stack.current()?;
    let (_, plan) = state.transient.selected(slot)?;
    if plan.choice.is_some()
        || plan.payload.is_some() != PAYLOAD
        || !parent.parameter_convention_checked
        || parent.operand_end != u32::MAX
        || call.dst.0 >= parent.reg_count
        || (plan.methods.check_receiver && state.call_stack.current_receiver_may_be_borrowed(call.dst))
        || plan.absent_handler.is_some_and(|pc| {
            !state.exception_handlers.excludes_target(
                &state.call_stack,
                state.call_stack.depth(),
                pc,
            )
        })
    {
        return None;
    }
    Some((plan, parent.reg_count))
}

impl RepeatedReturn {
    pub(super) fn link(
        state: &mut InterpreterState,
        call: &super::bound_cache::prefix::Plan,
        header: u32,
        after_make: u32,
        dst: Reg,
        owner: TypeId,
        tag: u32,
        width: u16,
    ) -> Maybe<Self> {
        let (slot, plan) = link_return::<true>(state, call, after_make, dst, owner, tag, width)?;
        // No call, handler, new receiver site or image change can intervene.
        let (payload, distance, edge) = (plan.payload?, plan.distance, plan.window.as_ref()?.edge);
        let paths = match edge {
            Some(edge) => edge.paths(state, header, call.receiver)?,
            None => None,
        };
        Some(Self {
            slot,
            payload,
            distance,
            paths,
        })
    }

    /// Identifies a linked return *only* within a single uninterrupted
    /// RepeatedUpdate. No dispatch can replace a plan in this interval.
    pub(super) fn slot(&self) -> u8 {
        self.slot
    }

    #[inline]
    pub(super) fn commit(
        &self,
        state: &mut InterpreterState,
        payload: Value,
        due: u64,
        poll_mask: u64,
    ) -> Maybe<Committed> {
        // This entry bypasses prepare. The repeated cursor has only proved
        // an inline integer, independently of the ordinary return window.
        if !payload.is_inline_int() {
            return None;
        }
        Candidate {
            slot: self.slot,
            payload: Some(payload),
            due,
            base: state.reg_base(),
        }
        .commit_checked(state, poll_mask)
    }
}

impl TerminalReturn {
    pub(super) fn link(
        state: &mut InterpreterState,
        call: &super::bound_cache::prefix::Plan,
        after_make: u32,
        dst: Reg,
        owner: TypeId,
        tag: u32,
        width: u16,
    ) -> Maybe<Self> {
        let (slot, plan) = link_return::<false>(state, call, after_make, dst, owner, tag, width)?;
        Some(Self {
            slot,
            distance: plan.distance,
        })
    }

    #[inline]
    pub(super) fn commit(
        &self,
        state: &mut InterpreterState,
        due: u64,
        poll_mask: u64,
    ) -> Maybe<Committed> {
        Candidate {
            slot: self.slot,
            payload: None,
            due,
            base: state.reg_base(),
        }
        .commit_checked(state, poll_mask)
    }
}

impl Candidate {
    /// No guest code, allocation or dispatch occurs between prepare and this
    /// decision. All rejections precede the allocator's atomic accounting.
    #[inline]
    pub(super) fn commit(&self, state: &mut InterpreterState, poll_mask: u64) -> Maybe<Committed> {
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::MissingPlan);
        let (_, plan) = state.transient.selected(self.slot)?;
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(plan.no_window);
        let w = plan.window.as_ref()?;
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::WindowFrame);
        let frame = state.call_stack.current()?;
        let parent = state.call_stack.parent()?;
        if !frame.parameter_convention_checked
            || !parent.parameter_convention_checked
            || frame.reg_count != w.producer_slots
            || parent.reg_count != w.caller_slots
            || frame.operand_end != u32::MAX
            || parent.operand_end != u32::MAX
            || (frame.reg_base as usize).checked_add(frame.reg_count as usize)?
                != state.registers.top()
        {
            return None;
        }
        self.commit_checked(state, poll_mask)
    }

    #[inline]
    fn commit_checked(&self, state: &mut InterpreterState, poll_mask: u64) -> Maybe<Committed> {
        use super::env_flags::{self, Flag};
        let (site, plan) = state.transient.selected(self.slot)?;
        let w = plan.window.as_ref()?;
        let limit = state.config.max_instructions;
        if limit != 0 && self.due > limit
            || state.transient.pending.is_some()
            || state.config.count_instructions
            || state.config.trace_enabled
            || state.hessian_input.is_some()
            || state.task_may_suspend
            || state.turn_yielded
            || (w.retirement.is_some() && state.config.typed_copy_limits.max_work == 0)
            || env_flags::dispatch_trace_mask() != 0
            || env_flags::is_set(Flag::TrapSelfref)
            || env_flags::is_set(Flag::TraceMatchtag)
            || env_flags::is_set(Flag::TraceGvd)
        {
            #[cfg(feature = "heap_census")]
            state.heap.variant_guard(if limit != 0 && self.due > limit {
                Refusal::Fuel
            } else if state.transient.pending.is_some() {
                Refusal::Pending
            } else {
                Refusal::ObservabilityOrLimits
            });
            return None;
        }
        // The folded suffix contains no intervening call. The same verdict
        // must already be live as would be required at ordinary consumption.
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::DirectOperands);
        if !plan.direct_operands.permitted(state, site.caller, u32::MAX) {
            return None;
        }
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::Projection);
        // SetVariantData and GetVariantData copy a Value verbatim. Only
        // the optional continuations beyond those operations assume an
        // inline integer. An observer is an obligation, a read edge is not.
        let projection = match (self.payload, w.projection) {
            (None, None) => None,
            (Some(value), Some(dst)) => Some((dst, value)),
            _ => return None,
        };
        if let Some(prefix) = &w.numeric {
            #[cfg(feature = "heap_census")]
            state.heap.variant_guard(Refusal::NumericGuard);
            if !self.payload?.is_inline_int() {
                return None;
            }
            prefix.check(state, self.base, self.payload, self.due, poll_mask)?;
        }
        // Up to here we have only inspected the active frames. This is the
        // last reversible point shared by the first projection, repeated
        // turns and terminal returns. A live cancellation source always
        // keeps the wire stop. For a deadline, check the actual instant at
        // this boundary. The numeric continuation has its own poll guard
        // because that suffix still runs in the ordinary dispatcher.
        if !super::dispatch_table::may_publish(state, state.global_instruction_count, self.due) {
            #[cfg(feature = "heap_census")]
            state.heap.variant_guard(Refusal::Poll);
            return None;
        }
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(Refusal::HeapGuard);
        let bits = state.heap.transient_variant(site.arity, |addr| {
            !state.cbgr_mutable_ptrs.contains(&addr)
                && !state.cbgr_allocations.contains(
                    &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                )
        })?;
        Some(Committed {
            bits,
            copies: w.copies,
            count: w.count,
            retirement: w.retirement,
            condition: w.condition,
            projection,
            edge: w.edge.filter(|_| self.payload.is_some_and(|v| v.is_inline_int())),
            end: plan.after_use,
            due: self.due,
        })
    }
}

/// Never retire a materialized owner before its final scalar read. If the
/// continuation contains an unresolved call, keep the real object and its
/// original slot intact until all runtime obligations have been discharged.
#[inline]
pub(super) fn consumed(state: &mut InterpreterState, reg: Reg, value: Value, arity: u32) {
    let Some(ticket) = &state.transient.pending else {
        return;
    };
    if state.global_instruction_count < ticket.due {
        return;
    }
    let t = *ticket;
    state.transient.cancel();
    if state.global_instruction_count != t.due
        || reg != t.result
        || t.arity != arity
        || value.to_bits() != t.bits
        || !(eligible(state) || t.methods.witnessed && Deferred::glue_owner(state, 0))
    {
        return;
    }
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    if frame.function != t.caller
        || frame.reg_base != t.base
        || frame.pc != t.after_use
        || state.get_reg(reg).to_bits() != t.bits
    {
        return;
    }
    if t.methods.witnessed && !t.methods.deferred {
        Deferred::terminal(state, t, value);
        return;
    }
    if t.methods.deferred {
        Deferred::observe(state, t);
        return;
    }
    if t.methods.resumes[0] != 0 || t.methods.skip_edge.is_some() {
        if frame.operand_end == u32::MAX {
            state.transient.watching = Some(
                state
                    .registers
                    .get_generation_epoch(t.base + u32::from(reg.0)),
            );
            state.transient.pending = Some(t);
            if t.methods.resumes[1] != 0 {
                observers::resume(state);
            }
        }
        return;
    }
    release(state, t, value);
}

/// A plain integer projection just selected by the actual interpreter.
/// Only the operand contract is reusable. The receiver and the entire
/// prefix that computes it must be checked anew before every early return.
pub(super) fn confirm_integer_projection(state: &mut InterpreterState, watch: &Watch, pc: u32) {
    if !verified_entry(state, watch.ticket.caller) {
        return;
    }
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    let Some((site, Some(plan))) = state
        .transient
        .cache
        .facts
        .get_index_mut(watch.ticket.proof.into())
    else {
        return;
    };
    if site.caller == frame.function
        && site.result == watch.ticket.result
        && watch.ticket.base == frame.reg_base
        && frame.operand_end == u32::MAX
        && let Some(prefix) = plan.window.as_mut().and_then(|w| w.numeric.as_mut())
    {
        prefix.confirm(pc, frame.pc);
    }
}

/// This hook runs only on the raw numeric receiver path with no arguments,
/// at entry to the selected frame or after the built-in projection has
/// computed its complete result. No lookup or provisional selection.
pub(super) fn selected_numeric(state: &mut InterpreterState, watch: &Watch) {
    if watch.ticket.methods.resumes[0] != 0 {
        discharge(state, watch, watch.ticket.methods.resumes[0]);
    }
}

/// The two successors have different proofs. A taken edge can skip an
/// observer entirely. On fallthrough only a proved arm may transfer the
/// watch to the frame's guarded receipts, without releasing the object.
#[inline]
pub(super) fn conditional_edge(state: &mut InterpreterState, end: u32, next: u32) {
    if state.transient.watching.is_some()
        && let Some(ticket) = state.transient.pending.as_ref()
        && let Some((from, to)) = ticket.methods.skip_edge
        && u32::from(from) == end
    {
        if u32::from(to) == next {
            if let Some(watch) = state.transient.take_watch() {
                discharge(state, &watch, to);
            }
        } else if next == end {
            if ticket.methods.after_try.is_some() {
                if let Some(watch) = state.transient.take_watch() {
                    Deferred::begin_arm(state, watch, end);
                }
            } else if ticket.methods.resumes[0] != 0 {
                observers::resume(state);
            }
        }
    }
}

fn discharge(state: &mut InterpreterState, watch: &Watch, expected: u16) {
    let mut t = watch.ticket;
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    if !eligible(state)
        || state.transient.pending.is_some()
        || frame.function != t.caller
        || frame.reg_base != t.base
        || frame.operand_end != u32::MAX
        || frame.pc != u32::from(expected)
        || (t.methods.check_receiver && state.call_stack.current_receiver_may_be_borrowed(t.result))
        || t.result.0 >= frame.reg_count
        || state
            .registers
            .get_generation_epoch(t.base + u32::from(t.result.0))
            != watch.slot
    {
        return;
    }
    let value = state.get_reg(t.result);
    if value.to_bits() != t.bits {
        return;
    }
    if t.methods.resumes[1] != 0 {
        t.methods.resumes = [t.methods.resumes[1], 0];
        state.transient.pending = Some(t);
        state.transient.watching = Some(watch.slot);
        return;
    }
    release(state, t, value);
}

// Before an inner projection takes a private vacancy, all enclosing
// owners must still occupy their original heap generations. The same
// identity and owner-shape checks also govern the real release.
fn live_receipt(state: &InterpreterState, t: Ticket, value: Value) -> Maybe<Object> {
    if !value.is_regular_ptr() || value.to_bits() != t.bits {
        return None;
    }
    let payload = value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let Some(object) = state.heap.get_object(payload) else {
        return None;
    };
    if object.generation() != t.generation || object.epoch() != t.epoch {
        return None;
    }
    if t.methods.deferred || t.methods.witnessed {
        let h = object.header();
        if h.flags != super::heap::ObjectFlags::VARIANT
            || h.refcount != 1
            || h.size as usize != 8 + t.arity as usize * size_of::<Value>()
            || state.heap.has_projections(object.as_ptr().addr())
        {
            return None;
        }
    }
    Some(object)
}

fn release(state: &mut InterpreterState, t: Ticket, value: Value) {
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    // The plan stores only an obligation, never a cached permission.
    // Check it at the release point, including after a reset or a cold miss.
    if let Some(pc) = t.absent_handler
        && !state.exception_handlers.excludes_target(
            &state.call_stack,
            state.call_stack.depth(),
            pc,
        )
    {
        return;
    }
    if !t
        .direct_operands
        .permitted(state, t.caller, frame.operand_end)
    {
        return;
    }
    let Some(object) = live_receipt(state, t, value) else {
        return;
    };
    // A deferred receipt can already have a different owner in its slot.
    if !t.methods.deferred || state.get_reg(t.result).to_bits() == t.bits {
        state.set_reg(t.result, Value::unit());
    }
    // SAFETY: the producer only moves this fresh shell within its private,
    // now popped frame. The consumer proof excludes aliases and all further
    // reads of this slot. The selected branch owns no destructor or handle.
    unsafe { state.heap.free(object) };
}

#[cold]
fn prove(
    module: &VbcModule,
    site: Site,
    reads: &mut super::dispatch_table::handlers::scalar_run::ReadCache,
    #[cfg(feature = "heap_census")] mut reached_consumer: impl FnMut(),
) -> Maybe<Plan> {
    let producer = module.get_function(site.producer)?;
    let caller = module.get_function(site.caller)?;
    if producer.id != site.producer
        || caller.id != site.caller
        || !consumer::private_slots(module, producer)
    {
        return None;
    }
    let DropPlan::Sum { owner, variants } = drop_plan::build(module, &producer.return_type).ok()?
    else {
        return None;
    };
    if owner != site.owner {
        return None;
    }
    let (_, fields) = variants.iter().find(|(tag, _)| *tag == site.tag)?;
    if fields.len() != site.arity as usize || fields.iter().any(|f| !matches!(f, DropPlan::Ignore))
    {
        return None;
    }

    let start = producer.bytecode_offset as usize;
    let body = module
        .bytecode
        .get(start..start.checked_add(producer.bytecode_length as usize)?)?;
    let mut pc = site.after_make as usize;
    let mut last = site.dst;
    let mut payload = None;
    let mut window = Some(Window {
        producer_slots: producer.register_count,
        caller_slots: caller.register_count,
        ..Window::default()
    });
    // A straight-line payload store starts the suffix. A leading branch
    // needs a separate proof of every path through the returned shell.
    for distance in 1..=16u64 {
        match decode_instruction(body, &mut pc).ok()? {
            Instruction::SetVariantData {
                variant,
                field: 0,
                value,
            } if distance == 1 && site.arity == 1 && variant == last && value != last => {
                payload = Some(value);
            }
            Instruction::Mov { dst, src } if src == last && Some(dst) != payload => {
                last = dst;
                window = window.and_then(|mut w| {
                    *w.copies.get_mut(w.count as usize)? = dst;
                    w.count += 1;
                    Some(w)
                });
            }
            Instruction::DropTyped {
                src,
                type_ref: ty @ TypeRef::Concrete(_),
            } if Some(src) == payload && drop_plan::has_trivial_cleanup(&ty) =>
            {
                window = window.and_then(|mut w| {
                    if w.retirement.is_some() {
                        return None;
                    }
                    // As in handle_drop_typed, a concrete Ignore action
                    // with positive work retires the slot without reading
                    // the value. No type equality is inferred. References
                    // have a different work policy and never match here.
                    // All private copies exclude this register.
                    w.retirement = Some(src);
                    Some(w)
                });
            }
            Instruction::Jmp { offset } if offset >= 0 => pc = pc.checked_add(offset as usize)?,
            end @ (Instruction::Ret { .. }
            | Instruction::JmpIf { .. }
            | Instruction::JmpNot { .. }) => {
                let (distance, choice) = match end {
                    Instruction::Ret { value }
                        if value == last && payload.is_some() == (site.arity == 1) =>
                    {
                        (distance, None)
                    }
                    Instruction::JmpIf { .. } | Instruction::JmpNot { .. }
                        if distance == 1 && site.arity == 1 =>
                    {
                        let start = site.after_make as usize;
                        (0, Some(choice::Choice::lower(body, start, site.dst)?))
                    }
                    _ => return None,
                };
                #[cfg(feature = "heap_census")]
                reached_consumer();
                let mut usage = consumer::last_use(
                    module,
                    caller,
                    producer,
                    site.resume as usize,
                    site.result,
                    site.tag,
                    site.arity as usize,
                )?;
                // The choice has an exact cost only at the active Make.
                // Keep deferred observations and speculative method replay
                // on their existing path until they can carry that proof.
                if choice.is_some() && (!usage.foldable || usage.numeric.is_some()) {
                    return None;
                }
                // A method cycle belongs to the complete owner preflight
                // only. In particular it cannot become an ordinary Window
                // edge, even if the observer linker subsequently declines.
                let observed = if usage.foldable { None } else { usage.cycle.take() };
                return Some(Plan {
                    #[cfg(feature = "heap_census")]
                    no_window: if window.is_none() {
                        Refusal::ProducerWindow
                    } else if usage.foldable || usage.numeric.is_some() {
                        Refusal::Unclassified
                    } else if usage.methods.deferred {
                        Refusal::ConsumerDeferred
                    } else if usage.methods.skip_edge.is_some() {
                        Refusal::ConsumerSkipEdge
                    } else if usage.methods.resumes[1] != 0 {
                        Refusal::ConsumerTwoMethods
                    } else if usage.methods.resumes[0] != 0 {
                        Refusal::ConsumerOneMethod
                    } else {
                        Refusal::ConsumerMultipleProjections
                    },
                    observer: observers::Edge::link(
                        reads, module, site, &usage, window.as_ref(), observed,
                    ),
                    payload,
                    choice,
                    after_use: usage.end,
                    distance: distance + usage.reads,
                    direct_operands: usage.direct_operands,
                    methods: usage.methods,
                    absent_handler: usage.absent_handler,
                    // The folded suffix can reproduce exactly one projection.
                    // Keep the real owner for every instruction in a longer chain.
                    window: window
                        .filter(|_| usage.foldable || usage.numeric.is_some())
                        .map(|w| Window {
                            edge: usage.projection.and_then(|out| {
                                reads.link_projection(
                                    module,
                                    site.caller,
                                    usage.end,
                                    out,
                                    [site.result, usage.condition],
                                    usage.cycle,
                                )
                            }),
                            numeric: usage.numeric,
                            condition: usage.condition,
                            projection: usage.projection,
                            ..w
                        }),
                });
            }
            _ => return None,
        }
    }
    None
}
