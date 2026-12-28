//! Repeated calls with a closed scalar return can share a single inactive
//! register window. No dispatch or callback can observe intermediate versions.
//! A failed store guard is a side exit before Bind. A miss in the allocator
//! after SetF materializes the producer at the uncharged constructor instead.
use super::super::super::arith_helpers::inline_int_i64;
use super::super::{
    Compute, Constructor, Input, Store, Value, extended, memory_collections, scalar_run,
};
use super::{
    Backedge, Edge, InterpreterResult, InterpreterState, Maybe, Opcode, POLL_MASK, Reg,
    method_dispatch, transient, validate_frame_parameter_convention,
};
use crate::{
    interpreter::env_flags::{self, Flag},
    value::{MAX_SMALL_INT, MIN_SMALL_INT},
};

struct Batch {
    slot: usize,
    base: u32,
    width: u16,
    update: Store,
    compute: Compute,
    sum: Constructor,
    payload: Input,
    projection: transient::RepeatedReturn,
    prefix: u64,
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
        let f = state.module.get_function(call.target)?;
        let width = f.register_count;
        let base = parent.reg_base.checked_add(u32::from(parent.reg_count))?;
        let depth = state.call_stack.depth();
        if call.args.count != 0
            || call.witnesses.is_some()
            || call.receiver.0 >= parent.reg_count
            || call.receiver == call.dst
            || !parent.receiver_may_be_borrowed(call.receiver)
            || f.params.len() != 1
            || f.closure_capture_count.unwrap_or(0) != 0
            || f.is_generator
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
            sum.end,
            sum.dst,
            sum.type_id,
            sum.tag,
            width,
        )?;
        if prefix.checked_add(projection.distance)? > cost {
            return None;
        }
        let payload = state
            .transient
            .iterations
            .selected(slot)
            .payload(projection.payload)?;
        Some(Self {
            slot,
            base,
            width,
            update,
            compute,
            sum,
            payload,
            projection,
            prefix,
        })
    }

    #[inline]
    fn advance(&self, state: &mut InterpreterState, edge: &Edge) -> Maybe<Values> {
        let reg = edge.call.receiver;
        let owner = state.get_reg(reg);
        if !owner.is_regular_ptr() {
            return None;
        }
        // Use the same fresh borrow and parent exposure as real call entry.
        // This cannot be a packed argument, the only dynamic ABI adaptation
        // for a checked, single-reference method.
        let receiver = method_dispatch::borrow_method_receiver(state, owner, reg, true).ok()?;
        let plan = state.transient.iterations.selected(self.slot);
        let (fields, reverse, relation, jump_on) =
            (plan.fields, plan.reverse, plan.relation, plan.jump_on);
        let record = memory_collections::RecordUpdate::borrow(state, receiver)?;
        let left = record.field(fields[0] as usize)?;
        let right = record.field(fields[1] as usize)?;
        let (a, b) = if reverse {
            (right, left)
        } else {
            (left, right)
        };
        let flag = scalar_run::binary(relation, a, b)?;
        if flag.is_truthy() == jump_on {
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
        if !values.read(self.payload).is_inline_int()
            || !record.try_store_scalar(self.update.field as usize, values.computed)
        {
            return None;
        }
        Some(values)
    }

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
        state.registers.set(self.base, self.sum.dst, window.bits);
        for &reg in &window.copies[..usize::from(window.count)] {
            state.registers.set(self.base, reg, window.bits);
        }
        if let Some(reg) = window.retirement {
            state.registers.set(self.base, reg, Value::unit());
        }
        state.context_stack.end_scope(state.call_stack.depth() + 1);
        #[cfg(feature = "heap_census")]
        state.heap.census_iteration_batch(turns);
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
    let turns = turns as u16; // bounded by POLL_MASK
    let Some(batch) = Batch::link(state, edge, slot, turns, cost) else {
        return Ok(None);
    };
    let mut last = None;
    // The dispatcher may already have consumed the very first Bind. No
    // speculative rewind: every exit observes the charge in place.
    let mut paid = u64::from(bind_paid);
    for i in 0..turns {
        let start = state.global_instruction_count;
        let Some(due) = start.checked_add(batch.prefix + batch.projection.distance - paid) else {
            break;
        };
        let Some(values) = batch.advance(state, edge) else {
            break;
        };
        #[cfg(feature = "heap_census")]
        {
            state.heap.census_origin = Some(crate::interpreter::heap::census::HeapOrigin {
                function_id: edge.call.target,
                pc: 0,
                caller: state.call_stack.current().map(|p| p.function),
                return_pc: Some(edge.call.resume),
            });
        }
        let Some(window) =
            batch
                .projection
                .commit(state, values.read(batch.payload), due, POLL_MASK)
        else {
            if let Some((completed, previous, old)) = last {
                batch.finish(state, completed, previous, old);
            }
            return batch.materialize(state, edge, values, paid).map(Some);
        };
        state.set_reg(edge.call.dst, Value::unit());
        extended::publish_projection(state, &window);
        last = Some((i + 1, values, window));
        if state.pc() != edge.header || state.global_instruction_count - start + paid != cost {
            break;
        }
        paid = 0;
    }
    let Some((completed, values, window)) = last else {
        return Ok(None);
    };
    batch.finish(state, completed, values, window);
    if !bind_paid {
        let caller = state.call_stack.current().expect("linked caller").function;
        state.transient.iterations.selected_mut(slot).backedge = Some(Backedge {
            caller,
            header: edge.header,
            cost: cost as u16, // bounded by the current poll window
        });
    }
    Ok(Some((batch.update.end as usize, Opcode::Extended)))
}
