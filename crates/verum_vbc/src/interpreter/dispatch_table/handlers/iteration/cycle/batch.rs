//! Repeated calls with a closed scalar return can share a single inactive
//! register window. No dispatch or callback can observe intermediate versions.
//! A failed store guard is a side exit before Bind. A miss in the allocator
//! after SetF materializes the producer at the uncharged constructor instead.
use super::super::super::arith_helpers::inline_int_i64;
use super::super::{
    Compute, Constructor, Input, Store, Value, extended, memory_collections, scalar_run,
};
use super::{
    Backedge, Edge, InterpreterResult, InterpreterState, Maybe, Opcode, Reg, method_dispatch,
    transient, validate_frame_parameter_convention,
};
use crate::{
    interpreter::env_flags::{self, Flag},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

#[cfg(feature = "heap_census")]
enum EarlyExit {
    DueOverflow,
    ProducerBranch,
    ScalarGuard,
    StorePoll,
    StoreGuard,
    ProjectionMiss,
}

// The same checked producer arithmetic is usable before New, when no
// physical receiver exists yet. This part never reads or writes the heap.
struct Cursor {
    reverse: bool,
    relation: Opcode,
    jump_on: bool,
    compute: Compute,
    payload: Input,
}

struct Batch {
    slot: usize,
    base: u32,
    width: u16,
    fields: [u32; 2],
    cursor: Cursor,
    update: Store,
    sum: Constructor,
    projection: transient::RepeatedReturn,
    prefix: u64,
    costs: [u64; 2],
    #[cfg(feature = "heap_census")]
    run: crate::interpreter::IterationRun,
    #[cfg(feature = "heap_census")]
    early: Maybe<EarlyExit>,
}

#[derive(Clone, Copy)]
struct Values {
    receiver: Value,
    left: Value,
    right: Value,
    flag: Value,
    computed: Value,
}

impl Values {
    #[inline]
    fn read(self, input: Input) -> Value {
        match input {
            Input::Left => self.left,
            Input::Right => self.right,
            Input::Predicate => self.flag,
            Input::Computed => self.computed,
            Input::Literal(i) => Value::from_i64(i64::from(i)),
        }
    }
}

impl Batch {
    fn link(
        state: &mut InterpreterState,
        edge: &Edge,
        slot: usize,
        turns: u16,
        cost: u64,
    ) -> Maybe<Self> {
        let call = &edge.call;
        let parent = state.call_stack.current()?;
        #[cfg(feature = "heap_census")]
        let caller = parent.function;
        let width = call.registers;
        let base = parent.reg_base.checked_add(u32::from(parent.reg_count))?;
        let depth = state.call_stack.depth();
        if !call.can_repeat()
            || call.receiver.0 >= parent.reg_count
            || call.receiver == call.dst
            || !parent.receiver_may_be_borrowed(call.receiver)
            || !state.call_stack.can_push()
            || !state
                .conventions
                .checked_mutable_edge(&state.module, parent.function, call.target)
            || state.transient.local_lists.departing(depth + 1)
            || state
                .exception_handlers
                .peek()
                .is_some_and(|h| h.stack_depth > depth)
            || state.transient.observes_branch()
            || !transient::verified_entry(state, call.target)
            || env_flags::is_set(Flag::TraceCalls)
            || !state.registers.can_repeat_frame(base, width, turns)
        {
            return None;
        }
        let plan = state.transient.iterations.selected(slot);
        let update = plan.store?;
        let sum = update.result?;
        let compute = update.compute?;
        if plan.owner != Reg(0) || sum.fields != 1 || compute.dst != update.src {
            return None;
        }
        // Bind, two reads, comparison, branch, renames, arithmetic, SetF, Make.
        let prefix = 8 + u64::from(plan.count);
        extended::validate_make_variant_typed(&state.module, sum.type_id, sum.tag, sum.fields)
            .ok()?;
        let projection = transient::RepeatedReturn::link(
            state,
            call,
            edge.header,
            sum.end,
            sum.dst,
            sum.type_id,
            sum.tag,
            width,
        )?;
        let through_return = prefix.checked_add(projection.distance)?;
        let costs = projection.paths.map_or([cost; 2], |paths| {
            paths.map(|steps| through_return + u64::from(steps))
        });
        if through_return > cost || !costs.contains(&cost) {
            return None;
        }
        let plan = state.transient.iterations.selected(slot);
        let payload = plan.payload(projection.payload)?;
        Some(Self {
            slot,
            base,
            width,
            fields: plan.fields,
            cursor: Cursor {
                reverse: plan.reverse,
                relation: plan.relation,
                jump_on: plan.jump_on,
                compute,
                payload,
            },
            update,
            sum,
            projection,
            prefix,
            costs,
            #[cfg(feature = "heap_census")]
            early: None,
            #[cfg(feature = "heap_census")]
            run: crate::interpreter::IterationRun {
                caller,
                header: edge.header,
                target: call.target,
                return_pc: call.resume,
                bind_paid: false,
                requested_turns: turns,
                projected_turns: 0,
                full_turns: 0,
                carried_turns: 0,
                forwarded_lanes: 0,
                saved_writes: 0,
                exit_pc: edge.header,
                scheduled_steps: costs[0].max(costs[1]),
                charged_steps: 0,
            },
        })
    }
}

impl Cursor {
    #[inline]
    fn advance(
        &self,
        receiver: Value,
        [left, right]: [Value; 2],
        alternate: &mut Maybe<Value>,
    ) -> Maybe<Values> {
        let (a, b) = if self.reverse {
            (right, left)
        } else {
            (left, right)
        };
        let flag = scalar_run::binary(self.relation, a, b)?;
        if flag.is_truthy() == self.jump_on {
            *alternate = Some(flag);
            return None;
        }
        // Never intern an out-of-line integer before deciding to take the
        // original path. The typed inputs here were proved by prepare().
        let mut values = Values {
            receiver,
            left,
            right,
            flag,
            computed: Value::unit(),
        };
        let c = self.compute;
        let n = scalar_run::arithmetic(
            c.op,
            inline_int_i64(values.read(c.a)),
            inline_int_i64(values.read(c.b)),
        )?;
        if !(MIN_SMALL_INT..=MAX_SMALL_INT).contains(&n) {
            return None;
        }
        values.computed = Value::from_i64(n);
        values.read(self.payload).is_inline_int().then_some(values)
    }
}

impl Batch {
    fn publish(&self, state: &mut InterpreterState, values: Values) {
        let plan = state.transient.iterations.selected(self.slot);
        state.registers.set(self.base, plan.owner, values.receiver);
        for &(dst, input) in &plan.writes[..usize::from(plan.live)] {
            state.registers.set(self.base, dst, values.read(input));
        }
    }

    fn finish(
        &self,
        state: &mut InterpreterState,
        turns: u16,
        values: Values,
        window: transient::Committed,
    ) {
        // The uninterrupted backedge touches only parent slots. Even slots
        // above top remain readable by the host, so reproduce the final
        // producer, including private vacancy bits and typed retirement.
        state
            .registers
            .retire_repeated_frame(self.base, self.width, turns, window.retirement);
        self.publish(state, values);
        self.publish_return(state, self.sum.dst, &window);
        state.context_stack.end_scope(state.call_stack.depth() + 1);
        #[cfg(feature = "heap_census")]
        {
            state.heap.census_iteration_batch(turns, self.run);
            if let Some(reason) = &self.early {
                let bins = state.heap.census_early_exits();
                let count = match reason {
                    EarlyExit::DueOverflow => &mut bins.due_overflow,
                    EarlyExit::ProducerBranch => &mut bins.producer_branch,
                    EarlyExit::ScalarGuard => &mut bins.scalar_guard,
                    EarlyExit::StorePoll => &mut bins.store_poll,
                    EarlyExit::StoreGuard => &mut bins.store_guard,
                    EarlyExit::ProjectionMiss => &mut bins.projection_miss,
                };
                *count = count.saturating_add(1);
            }
        }
        #[cfg(feature = "dispatch_samples")]
        crate::interpreter::samples::region("iteration_batch");
    }

    fn publish_return(
        &self,
        state: &mut InterpreterState,
        dst: Reg,
        window: &transient::Committed,
    ) {
        state.registers.set(self.base, dst, window.bits);
        for &reg in &window.copies[..usize::from(window.count)] {
            state.registers.set(self.base, reg, window.bits);
        }
        if let Some(reg) = window.retirement {
            state.registers.set(self.base, reg, Value::unit());
        }
    }

    /// Continue a completed backedge through the other successor of its
    /// comparison. No cost has been paid for the next Bind. Any decline,
    /// including an inclusive last value, leaves the completed turns
    /// visible at the header. No guest instruction is replayed.
    fn try_terminal(
        &self,
        state: &mut InterpreterState,
        edge: &Edge,
        receiver: Value,
        inputs: [Value; 2],
        flag: Value,
    ) -> Maybe<usize> {
        let plan = state.transient.iterations.selected(self.slot);
        let exit = plan.exit.as_ref()?;
        let test =
            memory_collections::direct_record(state, receiver)?.field(exit.field as usize)?;
        if !test.is_bool() || state.pc() != edge.header {
            return None;
        }
        let path = exit.paths[usize::from(test.is_truthy())]?;
        let first = plan.first;
        let sum = path.result;
        extended::validate_make_variant_typed(&state.module, sum.type_id, sum.tag, sum.fields)
            .ok()?;
        let proof = transient::TerminalReturn::link(
            state,
            &edge.call,
            sum.end,
            sum.dst,
            sum.type_id,
            sum.tag,
            self.width,
        )?;
        // Fused binding, two GetF, comparison, branch, then the selected
        // exit through Make and its independently linked return and IsVar.
        let due = state
            .global_instruction_count
            .checked_add(5 + u64::from(path.steps))?
            .checked_add(proof.distance)?;
        let window = proof.commit(state, due, super::POLL_MASK)?;

        // Successful admission charges the allocator. All operations below
        // are infallible. The comparison was within the reserved turn count.
        // This lifetime has its own drop map, independent of the payload arm.
        state
            .registers
            .retire_repeated_frame(self.base, self.width, 1, window.retirement);
        state.registers.set(self.base, Reg(0), receiver);
        for (reg, value) in first.into_iter().zip([inputs[0], inputs[1], flag]) {
            state.registers.set(self.base, reg, value);
        }
        for &reg in &path.writes[..usize::from(path.live)] {
            state.registers.set(self.base, reg, test);
        }
        self.publish_return(state, sum.dst, &window);
        state.set_reg(edge.call.dst, Value::unit());
        extended::publish_projection(state, &window, None);
        #[cfg(feature = "heap_census")]
        state.heap.census_terminal_return();
        Some(path.site as usize)
    }

    #[cold]
    fn materialize(
        &self,
        state: &mut InterpreterState,
        edge: &Edge,
        values: Values,
        paid: u64,
    ) -> InterpreterResult<(usize, Opcode)> {
        // Entry was fully checked and the window reserved before SetF.
        // Use ordinary entry to recreate metadata and the exact live stack.
        state.set_pc(edge.call.resume);
        let owner = state.get_reg(edge.call.receiver);
        method_dispatch::enter_planned_method(state, owner, edge.call.clone())?;
        validate_frame_parameter_convention(state)?;
        self.publish(state, values);
        state.global_instruction_count += self.prefix - 1 - paid;
        state.set_pc(self.update.end);
        #[cfg(feature = "heap_census")]
        state.heap.census_materialized_method();
        Ok((self.update.site as usize, Opcode::SetF))
    }
}

pub(super) fn run(
    state: &mut InterpreterState,
    edge: &Edge,
    slot: usize,
    turns: u64,
    cost: u64,
    bind_paid: bool,
) -> InterpreterResult<Maybe<(usize, Opcode)>> {
    let turns = u16::try_from(turns).expect("bounded iteration schedule");
    #[cfg(feature = "heap_census")]
    edge.probe(
        state,
        if bind_paid {
            "batch_warm"
        } else {
            "batch_physical"
        },
    );
    let Some(batch) = Batch::link(state, edge, slot, turns, cost) else {
        #[cfg(feature = "heap_census")]
        {
            let reason = if !edge.call.can_repeat() {
                "batch_call_shape"
            } else if state.call_stack.current().is_some_and(|f| {
                edge.call.receiver.0 < f.reg_count
                    && edge.call.receiver != edge.call.dst
                    && !f.receiver_may_be_borrowed(edge.call.receiver)
            }) {
                "batch_unmarked"
            } else {
                "batch_link"
            };
            edge.probe(state, reason);
        }
        return Ok(None);
    };
    // The first physical turn may have taken the shorter branch. Reserve
    // the longer path before the first store, then charge each chosen path.
    let width = batch.costs[0].max(batch.costs[1]);
    let turns = if width > cost {
        let reserved = super::private_turns(state, width, super::remaining(state), bind_paid);
        if reserved == 0 {
            return Ok(None);
        }
        turns.min(reserved as u16)
    } else {
        turns
    };
    #[cfg(feature = "heap_census")]
    let mut batch = {
        let mut batch = batch;
        batch.run.requested_turns = turns;
        batch
    };
    // The producer body can only write one inline integer. The consumer can
    // read its owner through other roots, so publish *every* SetF. Forward
    // its value to all matching reads, retaining the pre-store SSA versions
    // for the return and any materialization of the current producer.
    let reg = edge.call.receiver;
    let owner = state.get_reg(reg);
    if !owner.is_regular_ptr() {
        #[cfg(feature = "heap_census")]
        edge.probe(state, "batch_owner");
        return Ok(None);
    }
    let Ok(receiver) = method_dispatch::borrow_method_receiver(state, owner, reg, true, None)
    else {
        #[cfg(feature = "heap_census")]
        edge.probe(state, "batch_borrow");
        return Ok(None);
    };
    let Some((mut record, mut inputs)) = memory_collections::RepeatedUpdate::borrow(
        state,
        receiver,
        batch.fields,
        batch.update.field,
    ) else {
        #[cfg(feature = "heap_census")]
        edge.probe(state, "batch_storage");
        return Ok(None);
    };
    let mut last = None;
    let mut alternate = None;
    // The dispatcher may already have consumed the very first Bind. No
    // speculative rewind: every exit observes the charge in place.
    let mut paid = u64::from(bind_paid);
    for i in 0..turns {
        let (_, start) = record.position();
        let Some(due) = start.checked_add(batch.prefix + batch.projection.distance - paid) else {
            #[cfg(feature = "heap_census")]
            {
                batch.early = Some(EarlyExit::DueOverflow);
            }
            break;
        };
        let Some(values) = batch.cursor.advance(receiver, inputs, &mut alternate) else {
            #[cfg(feature = "heap_census")]
            {
                batch.early = Some(if alternate.is_some() {
                    EarlyExit::ProducerBranch
                } else {
                    EarlyExit::ScalarGuard
                });
            }
            break;
        };
        if !record.store(values.computed, due) {
            #[cfg(feature = "heap_census")]
            {
                batch.early = Some(if record.store_poll {
                    EarlyExit::StorePoll
                } else {
                    EarlyExit::StoreGuard
                });
            }
            break;
        }
        let Some(()) = record.project(
            &edge.call,
            &batch.projection,
            values.read(batch.cursor.payload),
            due,
        ) else {
            if let Some((completed, previous)) = last {
                #[cfg(feature = "heap_census")]
                {
                    batch.early = Some(EarlyExit::ProjectionMiss);
                }
                let old = record.finish();
                batch.finish(state, completed, previous, old);
            }
            return batch.materialize(state, edge, values, paid).map(Some);
        };
        last = Some((i + 1, values));
        let (pc, end) = record.position();
        // Only accumulate scalars under the exclusive storage loan. Finish
        // records one sample after the loan ends, even on later deopt.
        #[cfg(feature = "heap_census")]
        {
            batch.run.bind_paid = bind_paid;
            batch.run.projected_turns = i + 1;
            (
                batch.run.carried_turns,
                batch.run.forwarded_lanes,
                batch.run.saved_writes,
            ) = record.carry_counts();
            batch.run.exit_pc = pc;
            batch.run.charged_steps += end - start;
        }
        if pc != edge.header || !batch.costs.contains(&(end - start + paid)) {
            break;
        }
        #[cfg(feature = "heap_census")]
        {
            batch.run.full_turns = i + 1;
        }
        for (input, field) in inputs.iter_mut().zip(batch.fields) {
            if field == batch.update.field {
                *input = values.computed;
            }
        }
        paid = 0;
    }
    let Some((completed, values)) = last else {
        // Empty attempts are absent from iteration_runs and early_exits.
        // A failed projection after SetF is already counted by materialize.
        #[cfg(feature = "heap_census")]
        edge.probe(
            state,
            match batch.early {
                Some(EarlyExit::DueOverflow) => "first_overflow",
                Some(EarlyExit::ProducerBranch) => "first_branch",
                Some(EarlyExit::ScalarGuard) => "first_scalar",
                Some(EarlyExit::StorePoll) => "first_poll",
                Some(EarlyExit::StoreGuard) => "first_store",
                None | Some(EarlyExit::ProjectionMiss) => "first_other",
            },
        );
        return Ok(None);
    };
    let terminal = alternate.filter(|_| record.can_exit());
    let window = record.finish();
    batch.finish(state, completed, values, window);
    if !bind_paid {
        let caller = state.call_stack.current().expect("linked caller").function;
        #[cfg(feature = "heap_census")]
        edge.probe(state, "hint_installed");
        state.transient.iterations.selected_mut(slot).backedge = Some(Backedge {
            caller,
            header: edge.header,
            cost: width as u16, // bounded by the current poll window
        });
    }
    let site = terminal
        .and_then(|flag| batch.try_terminal(state, edge, receiver, inputs, flag))
        .unwrap_or(batch.update.end as usize);
    Ok(Some((site, Opcode::Extended)))
}

mod closed;
pub(in crate::interpreter::dispatch_table::handlers) use closed::closed_route;
