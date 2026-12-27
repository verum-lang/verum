//! Retire a final buffer and its private header only as the allocating
//! frame departs. A successful DropTyped alone leaves the producer slot
//! intact and cannot justify invalidating another register's contents.

use super::{
    Allocation, FunctionId, Growth, InterpreterState, Maybe, OBJECT_HEADER_SIZE, Object, Reg,
    Value, eligible,
};
use crate::interpreter::transient::ListPlan;
use verum_common::List;

#[derive(Clone, Copy, PartialEq)]
struct Site(FunctionId, Reg, u32);

struct Local {
    producer: Growth,
    binding: Reg,
    len: usize,
    dropped: bool,
}

fn matches_frame(state: &InterpreterState, p: &Growth, binding: Reg) -> bool {
    let (Some(frame), Some(function)) = (
        state.call_stack.current(),
        state.module.get_function(p.function),
    ) else {
        return false;
    };
    frame.function == p.function
        && frame.reg_base == p.base
        && frame.parameter_convention_checked
        && frame.operand_end == u32::MAX
        && frame.reg_count == function.register_count
        && p.list.0 < frame.reg_count
        && binding.0 < frame.reg_count
        && frame
            .reg_base
            .checked_add(u32::from(frame.reg_count))
            .map(|n| n as usize)
            == Some(state.registers.top())
}

#[derive(Default)]
pub(in crate::interpreter) struct Locals {
    cache: List<Maybe<(Site, Maybe<ListPlan>)>>,
    depth: usize,
    active: List<Local>,
}

impl Locals {
    pub(in crate::interpreter) fn interrupt(&mut self) {
        self.active.clear();
        self.depth = 0;
    }

    pub(super) fn track(
        state: &mut InterpreterState,
        mut producer: Growth,
        backing: &Object,
        capacity: usize,
        len: usize,
    ) {
        // One bounded cohort. Never displace an outer frame's evidence
        // during a call, nor let a cache collision trigger repeated analysis.
        const SITES: usize = 256;
        let depth = state.call_stack.depth();
        let locals = &mut state.transient.local_lists;
        // The final scalar-carrier check must stay bounded even for a large
        // guest array. Larger values retain normal lifetime.
        if len > 1024 || (locals.depth != 0 && locals.depth != depth) || locals.active.len() >= 8 {
            return;
        }
        let key = Site(producer.function, producer.list, producer.visit.after_push);
        if locals.cache.is_empty() {
            locals.cache.resize(SITES, None);
        }
        let index = (key.0.0.wrapping_mul(31) ^ key.2) as usize % SITES;
        let (saved, plan) = *locals.cache[index]
            .get_or_insert_with(|| (key, ListPlan::prove(&state.module, key.0, key.1, key.2)));
        let Some(plan) = plan else { return };
        if saved != key
            || !matches_frame(state, &producer, plan.binding)
            || !plan.permitted(state, producer.function, len)
        {
            return;
        }
        producer.backing = Allocation::issued(backing);
        producer.capacity = capacity;
        let locals = &mut state.transient.local_lists;
        locals.depth = depth;
        locals.active.push(Local {
            producer,
            binding: plan.binding,
            len,
            dropped: false,
        });
    }

    pub(in crate::interpreter) fn dropped(
        &mut self,
        depth: usize,
        src: Reg,
        value: Value,
        length: u64,
    ) {
        if self.depth != depth {
            return;
        }
        for local in &mut self.active {
            if local.binding == src
                && local.len as u64 == length
                && value.as_ptr::<u8>().addr() == local.producer.owner.address
            {
                local.dropped = true;
            }
        }
    }

    #[inline]
    pub(in crate::interpreter) fn departing(&self, depth: usize) -> bool {
        self.depth != 0 && self.depth == depth
    }

    pub(in crate::interpreter) fn finish(state: &mut InterpreterState, result: Value) {
        let locals = &mut state.transient.local_lists;
        locals.depth = 0;
        while let Some(local) = state.transient.local_lists.active.pop() {
            if let Some((owner, backing)) = local.check(state, result) {
                // Erase the last temporary before returning either allocation
                // to the heap. Normal pop invalidates this slot's generation.
                state.set_reg(local.producer.list, Value::unit());
                // SAFETY: both live identities still belong to the private
                // construction. The binding has completed its trivial drop,
                // no allowed operation published either address, and the
                // remaining register was just cleared before frame teardown.
                unsafe {
                    state.heap.free(backing);
                    state.heap.free(owner);
                }
            }
        }
    }
}

impl Local {
    fn check(&self, state: &InterpreterState, result: Value) -> Maybe<(Object, Object)> {
        let p = &self.producer;
        if !self.dropped || !eligible(state, p.function) || !matches_frame(state, p, self.binding) {
            return None;
        }
        let slot = p.base + u32::from(p.list.0);
        let value = state.get_reg(p.list);
        if !state.registers.is_live_slot(slot)
            || state.registers.get_generation_epoch(slot) != p.slot
            || !state.get_reg(self.binding).is_unit()
            || !value.is_regular_ptr()
            || result.to_bits() == value.to_bits()
            || state.heap.has_projections(p.owner.address)
            || state.heap.has_projections(p.backing.address)
        {
            return None;
        }
        let owner = p.owner.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let bytes = owner.data_slice();
        let field =
            |i: usize| Value::from_bits(u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap()));
        let address = field(16);
        if field(0).try_as_i64()? != self.len as i64
            || field(8).try_as_i64()? != p.capacity as i64
            || !address.is_regular_ptr()
            || result.to_bits() == address.to_bits()
        {
            return None;
        }
        let backing = p.backing.live(
            state,
            address.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            p.capacity,
        )?;
        // A nominal element declaration alone does not describe erased writes.
        for slot in backing
            .data_slice()
            .chunks_exact(size_of::<Value>())
            .take(self.len)
        {
            let value = Value::from_bits(u64::from_ne_bytes(slot.try_into().ok()?));
            if !(value.is_float() || value.is_int() || value.is_bool()) {
                return None;
            }
        }
        Some((owner, backing))
    }
}
