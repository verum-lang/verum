//! A real variant keeps its watch until the final selection discharges it.
//! A private producer may avoid publication only if preflight evaluates
//! the entire path, including all methods, before the irreversible charge.
use super::{InterpreterState, Maybe, Site, consumer, verified_entry};
use crate::interpreter::{
    dispatch_table::handlers::scalar_run,
    env_flags::{self, Flag},
};

#[derive(Clone, Copy)]
pub(super) struct Edge {
    pc: u32,
    width: u16,
    slot: u8,
    condition: super::Reg,
    projection: super::Reg,
    private_producer: Maybe<Source>,
}

#[derive(Clone, Copy)]
struct Source {
    copies: [super::Reg; 4],
    count: u8,
    retirement: Maybe<super::Reg>,
    producer_slots: u16,
    closed: Maybe<super::ProjectionEdge>,
}

impl Edge {
    pub(super) fn link(
        reads: &mut scalar_run::ReadCache,
        module: &crate::module::VbcModule,
        site: Site,
        usage: &consumer::Consumption,
        producer: Maybe<&super::Window>,
        cycle: Maybe<super::Cycle>,
    ) -> Maybe<Self> {
        let methods = usage.methods;
        if methods.deferred || methods.witnessed || usage.reads != 3 {
            return None;
        }
        let projection = usage.projection?;
        // Never execute the bypass arm under the fallthrough's obligations.
        // Conversely, the first of two observers must not discharge both.
        let pc = match (methods.resumes, methods.skip_edge) {
            ([first, second], None) if first != 0 && second != 0 => usage.end,
            ([first, 0], Some((from, _))) if first != 0 => u32::from(from),
            _ => return None,
        };
        let width = module.get_function(site.caller)?.register_count;
        let resumes = methods
            .resumes
            .strip_suffix(&[0])
            .unwrap_or(&methods.resumes);
        let slot = reads.link_observers(
            module,
            site.caller,
            pc,
            site.result,
            resumes,
            usage.observer_header,
        )?;
        Some(Self {
            pc,
            width,
            slot,
            condition: usage.condition,
            projection,
            private_producer: producer.map(|w| Source {
                copies: w.copies,
                count: w.count,
                retirement: w.retirement,
                producer_slots: w.producer_slots,
                closed: cycle.and_then(|scope| {
                    reads.link_method_projection(
                        module,
                        site.caller,
                        usage.end,
                        [site.result, usage.condition, projection],
                        super::MethodCycle {
                            scope,
                            resumes: methods.resumes,
                            skip_edge: methods.skip_edge,
                        },
                    )
                }),
            }),
        })
    }

    // Only New can use this graph. Its caller has verified the exact
    // producer site and current frame. Keep the return proof tied to the
    // original bounded producer copies, even when Window filtered them out.
    pub(super) fn closed_return(
        self,
        state: &InterpreterState,
        plan: &super::Plan,
        producer_slots: u16,
        caller_slots: u16,
    ) -> Maybe<super::WarmReturn> {
        let source = self.private_producer?;
        if self.width != caller_slots
            || source.producer_slots != producer_slots
            || plan.methods.witnessed
            || plan.methods.deferred
            || plan.methods.borrowed_pair
            || state.transient.pending.is_some()
            || state.transient.observes_branch()
            || !state.heap.keeps_epoch_for_variant()
        {
            return None;
        }
        let (_, guard) = self.obligations(plan)?;
        if guard.is_some_and(|prefix| !prefix.permitted(state)) {
            return None;
        }
        Some(super::WarmReturn {
            copies: source.copies,
            count: source.count,
            retirement: source.retirement,
            condition: self.condition,
            projection: Some(self.projection),
            edge: Some(source.closed?),
            payload: plan.payload,
            distance: plan.distance,
            end: plan.after_use,
        })
    }
}

// Both dispatchers have published the extraction or the actual branch along
// with its instruction count. Never enter on an assumed branch outcome, a
// changed generation, or a continuation with a partially discharged ticket.
#[inline]
pub(super) fn resume(state: &mut InterpreterState) {
    if let Some(slot) = checked_slot(state) {
        scalar_run::run_observers(state, slot);
    }
}

fn checked_slot(state: &InterpreterState) -> Maybe<u8> {
    let active = &state.transient;
    let ticket = active.pending.as_ref()?;
    let (site, plan) = active.selected(ticket.proof)?;
    let edge = plan.observer?;
    let frame = state.call_stack.current()?;
    if frame.pc != edge.pc
        || frame.reg_count != edge.width
        || frame.function != site.caller
        || frame.function != ticket.caller
        || frame.reg_base != ticket.base
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize != state.registers.top()
        || ticket.arity != 1
        || site.result != ticket.result
        || ticket.result.0 >= frame.reg_count
        || ticket.methods.resumes != plan.methods.resumes
        || state.global_instruction_count < ticket.due
        || !verified_entry(state, frame.function)
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || state.pending_deref_receiver.is_some()
        || state.pending_call_witness.is_some()
        || state.method_profile.is_some()
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceGvd)
        || env_flags::is_set(Flag::TraceExceptions)
        || ticket.methods.check_receiver && frame.receiver_may_be_borrowed(ticket.result)
        || state
            .registers
            .get_generation_epoch(ticket.base + u32::from(ticket.result.0))
            != active.watching?
    {
        return None;
    }
    let owner = state.get_reg(ticket.result);
    if owner.to_bits() != ticket.bits || !owner.is_regular_ptr() {
        return None;
    }
    let data = owner.as_ptr::<u8>().wrapping_add(super::OBJECT_HEADER_SIZE);
    let live = state.heap.get_object(data)?;
    (live.generation() == ticket.generation && live.epoch() == ticket.epoch).then_some(edge.slot)
}

#[cfg(test)]
#[path = "../../../tests/interpreter/transient_observers.rs"]
pub(super) mod tests;

/// Borrow the exact call obligations from this producer's verified
/// consumption proof. The graph cannot mint, shorten or reorder them.
/// No borrowed evidence survives publication or a return to the dispatcher.
pub(in crate::interpreter) struct ObserverAdmission<'a> {
    pub(in crate::interpreter) slot: u8,
    pub(in crate::interpreter) start: u32,
    pub(in crate::interpreter) operands: [super::Reg; 3],
    pub(in crate::interpreter) payload: super::Value,
    pub(in crate::interpreter) due: u64,
    resumes: &'a [u16],
    guard: Maybe<&'a consumer::numeric::Prefix>,
}

impl ObserverAdmission<'_> {
    pub(in crate::interpreter) fn resumes(&self) -> &[u16] {
        self.resumes
    }

    pub(in crate::interpreter) fn stage_guard(
        &self,
        state: &InterpreterState,
        base: u32,
        write: impl FnMut(super::Reg, super::Value) -> Maybe<()>,
    ) -> Maybe<u64> {
        let Some(guard) = self.guard else {
            return Some(self.due);
        };
        guard.stage_fallthrough(state, base, self.payload, self.due, write)
    }
}

impl Edge {
    fn obligations(
        self,
        plan: &super::Plan,
    ) -> Maybe<(&[u16], Maybe<&consumer::numeric::Prefix>)> {
        match (plan.methods.resumes, plan.methods.skip_edge) {
            ([first, last], None) if first != 0 && last > first && self.pc == plan.after_use => {
                Some((&plan.methods.resumes[..], None))
            }
            ([first, 0], Some((from, to)))
                if u32::from(from) == self.pc
                    && plan.after_use < self.pc
                    && from < first
                    && first <= to
                    && !env_flags::is_set(Flag::TraceEqRuntime) =>
            {
                let prefix = plan.window.as_ref()?.numeric.as_ref()?;
                Some((&plan.methods.resumes[..1], Some(prefix)))
            }
            _ => None,
        }
    }
}

fn admit<'a>(
    state: &'a InterpreterState,
    candidate: &super::Candidate,
) -> Maybe<ObserverAdmission<'a>> {
    let (site, plan) = state.transient.selected(candidate.slot)?;
    let edge = plan.observer?;
    let caller = state.call_stack.parent()?;
    let producer = state.call_stack.current()?;
    let depth = state.call_stack.depth();
    let (resumes, guard) = edge.obligations(plan)?;
    if edge.private_producer.is_none()
        || site.arity != 1
        || plan.methods.witnessed
        || plan.methods.deferred
        || !caller.parameter_convention_checked
        || !producer.parameter_convention_checked
        || caller.function != site.caller
        || producer.function != site.producer
        || producer.pc != site.after_make
        || producer.return_reg != site.result
        || producer.return_pc != site.resume
        || producer.caller_base != caller.reg_base
        || edge.width != caller.reg_count
        || caller.reg_base != candidate.base
        || caller.operand_end != u32::MAX
        || producer.operand_end != u32::MAX
        || producer.reg_count != state.module.get_function(site.producer)?.register_count
        || caller.reg_base.checked_add(u32::from(caller.reg_count))? != producer.reg_base
        || producer
            .reg_base
            .checked_add(u32::from(producer.reg_count))? as usize
            != state.registers.top()
        || plan.methods.check_receiver && caller.receiver_may_be_borrowed(site.result)
        || plan.absent_handler.is_some_and(|pc| {
            !state
                .exception_handlers
                .excludes_target(&state.call_stack, depth - 1, pc)
        })
        || !plan
            .direct_operands
            .permitted(state, caller.function, caller.operand_end)
        || !verified_entry(state, site.caller)
        || !verified_entry(state, site.producer)
        || state.transient.pending.is_some()
        || state.transient.observes_branch()
        || !state.heap.keeps_epoch_for_variant()
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || state.config.typed_copy_limits.max_work == 0
        || state.global_instruction_count.checked_add(plan.distance)? != candidate.due
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceMatchtag)
        || env_flags::is_set(Flag::TraceGvd)
        || env_flags::is_set(Flag::TraceExceptions)
    {
        return None;
    }
    Some(ObserverAdmission {
        slot: edge.slot,
        start: edge.pc,
        operands: [site.result, edge.condition, edge.projection],
        payload: candidate.payload?,
        due: candidate.due,
        resumes,
        guard,
    })
}

pub(super) fn preview(
    state: &InterpreterState,
    candidate: &super::Candidate,
) -> Maybe<scalar_run::ObserverImage> {
    let admission = admit(state, candidate)?;
    state
        .transient
        .indexed_reads
        .preview_observers(state, admission)
}

impl super::Candidate {
    pub(in crate::interpreter) fn may_observe(&self, state: &InterpreterState) -> bool {
        state.transient.selected(self.slot).is_some_and(|(_, p)| {
            (p.methods.resumes[1] != 0
                || (p.methods.skip_edge.is_some()
                    && p.window.as_ref().is_some_and(|w| w.numeric.is_some())))
                && p.observer
                    .is_some_and(|edge| edge.private_producer.is_some())
        })
    }

    // Only physical producers reach this gate. In particular no batch may
    // replay an image, its result, or any authority across two iterations.
    pub(in crate::interpreter) fn commit_observed(
        &self,
        state: &mut InterpreterState,
    ) -> Maybe<(super::Committed, scalar_run::ObserverImage)> {
        let (_, plan) = state.transient.selected(self.slot)?;
        let edge = plan.observer?;
        let source = edge.private_producer?;
        let projection = Some((edge.projection, self.payload?));
        let image = preview(state, self)?;
        #[cfg(feature = "heap_census")]
        state.heap.variant_guard(super::Refusal::HeapGuard);
        // All guards are paid before taking this vacancy. No allocation,
        // guest code or cache fill may occur during the private interval.
        let bits = state.heap.transient_variant(1, |addr| {
            !state.cbgr_mutable_ptrs.contains(&addr)
                && !state.cbgr_allocations.contains(
                    &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                )
        })?;
        Some((
            super::Committed {
                bits,
                copies: source.copies,
                count: source.count,
                retirement: source.retirement,
                condition: edge.condition,
                projection,
                edge: None,
                end: plan.after_use,
                due: self.due,
            },
            image,
        ))
    }
}
