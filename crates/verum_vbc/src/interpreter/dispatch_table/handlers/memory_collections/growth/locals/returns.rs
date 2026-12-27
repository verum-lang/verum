//! One fixed array per caller can cross a verified direct return. Its constructor
//! temporary and its caller-side binding are distinct lifetimes. Preserve
//! the original pair until both have ended, even across loop iterations.
use super::{
    Allocation, FunctionId, InterpreterState, List, Locals, Maybe, Object, Reg, Value, eligible,
    live_array, slot_generation,
};
use crate::{TypeId, TypeRef, interpreter::transient::ReturnPlan};

#[derive(Clone, Copy, PartialEq)]
struct Site {
    producer: FunctionId,
    root: Reg,
    after_new: u32,
    caller: FunctionId,
    resume: u32,
    output: Reg,
}

const SITES: usize = 32;
// Deeper consumers still execute normally without early retirement.
const MAX_HELD: usize = 8;

impl Site {
    // A producer can have many callers with identical low PC bits. Cache
    // negative proofs as well, without letting one obscure an adjacent site.
    fn index(self, cache: &[Maybe<(Site, Maybe<ReturnPlan>)>]) -> Maybe<usize> {
        let key = self.producer.0.rotate_left(11)
            ^ self.caller.0.rotate_left(23)
            ^ self.after_new.rotate_left(7)
            ^ self.resume
            ^ u32::from(self.root.0).rotate_left(16)
            ^ u32::from(self.output.0);
        let first = key.wrapping_mul(0x9e37_79b9) >> (u32::BITS - SITES.ilog2());
        (0..4).map(|i| (first as usize + i) % SITES).find(|&index| {
            cache[index]
                .as_ref()
                .is_none_or(|(saved, _)| *saved == self)
        })
    }
}

struct Ticket {
    site: Site,
    base: u32,
    binding: Reg,
    generation: (u32, u16),
    slot: (u32, u16),
    after_ret: u32,
    owner: Allocation,
    backing: Allocation,
    capacity: usize,
    length: usize,
    value: Value,
    dropped: bool,
}

#[derive(Default)]
pub(super) struct Returns {
    cache: List<Maybe<(Site, Maybe<ReturnPlan>)>>,
    building: usize,
    pending: Maybe<Ticket>,
    depth: usize,
    held: Maybe<Ticket>,
    // The current frame remains inline. Only successfully delivered nested
    // returns park an outer grant, in strictly increasing caller depth.
    outer: List<(usize, Ticket)>,
    awaiting: bool,
}

impl Locals {
    pub(in crate::interpreter) fn return_candidate(
        state: &mut InterpreterState,
        root: Reg,
        capacity: usize,
        owner: &Object,
        backing: &Object,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let f = state.module.get_function(frame.function)?;
        let TypeRef::Array { length, .. } = &f.return_type else {
            return None;
        };
        let parent = state.call_stack.parent()?;
        let depth = state.call_stack.depth();
        let site = Site {
            producer: frame.function,
            root,
            after_new: frame.pc,
            caller: parent.function,
            resume: frame.return_pc,
            output: frame.return_reg,
        };
        if *length > capacity as u64
            || !eligible(state, site.producer)
            || !eligible(state, site.caller)
            || !frame.parameter_convention_checked
            || !parent.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || parent.operand_end != u32::MAX
            || frame.caller_base != parent.reg_base
            || parent.pc != site.resume
            || frame.reg_count != f.register_count
            || root.0 >= frame.reg_count
            || parent.reg_count != state.module.get_function(site.caller)?.register_count
            || site.output.0 >= parent.reg_count
            || parent.reg_base.checked_add(u32::from(parent.reg_count))? != frame.reg_base
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                != state.registers.top()
            || owner.type_id() != TypeId::LIST
            || backing.type_id() != TypeId::LIST
        {
            return None;
        }
        let active = &mut state.transient.local_lists.returned;
        if active.pending.is_some()
            || active.awaiting
            || active.depth > depth - 1
            || (active.depth == depth - 1 && active.held.as_ref().is_some_and(|t| t.site != site))
            || (active.depth < depth - 1 && active.outer.len() >= MAX_HELD - 1)
        {
            return None;
        }
        if active.cache.is_empty() {
            active.cache.resize_with(SITES, || None);
        }
        let index = site.index(active.cache.as_slice())?;
        active.cache[index].get_or_insert_with(|| {
            (
                site,
                ReturnPlan::prove(
                    &state.module,
                    site.producer,
                    root,
                    site.after_new,
                    site.caller,
                    site.resume,
                    site.output,
                ),
            )
        });
        let (saved, plan) = state.transient.local_lists.returned.cache[index].as_ref()?;
        let plan = plan.as_ref()?;
        if *saved != site
            || plan.binding.0 >= parent.reg_count
            || !plan.permitted(state, site.caller, site.producer)
        {
            return None;
        }
        let ticket = Ticket {
            site,
            base: parent.reg_base,
            binding: plan.binding,
            generation: slot_generation(state, parent.reg_base, plan.binding)?,
            slot: slot_generation(state, frame.reg_base, root)?,
            after_ret: plan.after_ret,
            owner: Allocation::issued(owner),
            backing: Allocation::issued(backing),
            capacity,
            length: plan.length,
            value: state.get_reg(root),
            dropped: false,
        };
        let active = &mut state.transient.local_lists.returned;
        active.pending = Some(ticket);
        active.building = depth;
        Some(())
    }
}

impl Returns {
    pub(super) fn interrupt(&mut self) {
        self.held = None;
        self.outer.clear();
        self.pending = None;
        self.depth = 0;
        self.building = 0;
        self.awaiting = false;
    }

    pub(super) fn begin(&mut self, depth: usize, plain: bool) {
        if self.depth == depth {
            if plain && !self.awaiting {
                self.awaiting = true;
            } else {
                self.interrupt();
            }
        }
    }

    pub(super) fn selected(&mut self, depth: usize) {
        if self.depth == depth {
            self.awaiting = false;
        }
    }

    pub(super) fn end(&mut self) {
        if self.awaiting {
            self.interrupt();
        }
    }

    pub(super) fn dropped(&mut self, depth: usize, reg: Reg, value: Value, length: u64) {
        if self.depth == depth
            && let Some(t) = &mut self.held
            && t.binding == reg
        {
            t.dropped = t.value == value && t.length as u64 == length;
        }
    }

    #[inline]
    pub(super) fn departing(&self, depth: usize) -> bool {
        self.depth == depth || self.building == depth
    }

    pub(super) fn finish(state: &mut InterpreterState, depth: usize, result: Value) {
        let active = &mut state.transient.local_lists.returned;
        if active.depth == depth {
            if active.awaiting {
                active.interrupt();
                return;
            }
            let departing = active.held.take();
            if let Some((parent, ticket)) = active.outer.pop() {
                active.depth = parent;
                active.held = Some(ticket);
            } else {
                active.depth = 0;
            }
            if let Some(t) = departing {
                t.release(state, depth, result);
            }
            return;
        }
        active.building = 0;
        let Some(ticket) = active.pending.take() else {
            return;
        };
        if ticket.delivered(state, result).is_none() {
            return;
        }
        // Only a successful return to the same caller slot ends the previous
        // temporary. A deeper call must retain the suspended caller's grant
        // until that frame can observe its own DropTyped and return.
        let active = &mut state.transient.local_lists.returned;
        if active.depth != 0 && active.depth < depth - 1 {
            if active.outer.try_reserve(1).is_err() {
                return;
            }
            if let Some(outer) = active.held.take() {
                active.outer.push((active.depth, outer));
            }
        }
        active.depth = depth - 1;
        if let Some(previous) = active.held.replace(ticket) {
            previous.release(state, depth - 1, result);
        }
    }
}

impl Ticket {
    fn delivered(&self, state: &InterpreterState, result: Value) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        if frame.function != self.site.producer
            || frame.pc != self.after_ret
            || frame.return_pc != self.site.resume
            || frame.return_reg != self.site.output
            || frame.caller_base != self.base
            || !eligible(state, frame.function)
            || self.value != result
            || state.get_reg(self.site.root) != self.value
            || slot_generation(state, frame.reg_base, self.site.root)? != self.slot
        {
            return None;
        }
        self.storage(state, Value::unit())?;
        Some(())
    }

    fn storage(&self, state: &InterpreterState, result: Value) -> Maybe<(Object, Object)> {
        let (owner, backing) = live_array(
            state,
            &self.owner,
            &self.backing,
            self.capacity,
            self.length,
            self.value,
            result,
        )?;
        super::super::super::direct_record(state, self.value)?;
        super::super::super::direct_record(state, Value::from_ptr(backing.as_ptr().cast::<u8>()))?;
        Some((owner, backing))
    }

    fn release(self, state: &mut InterpreterState, depth: usize, result: Value) -> Maybe<()> {
        let frame = state.call_stack.at(depth - 1)?;
        if !self.dropped
            || !eligible(state, self.site.caller)
            || frame.function != self.site.caller
            || frame.reg_base != self.base
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || !state.registers.get(self.base, self.binding).is_unit()
            || slot_generation(state, self.base, self.binding)?
                != (self.generation.0.checked_add(1)?, self.generation.1)
        {
            return None;
        }
        let (owner, backing) = self.storage(state, result)?;
        if state.registers.get(self.base, self.site.output) == self.value {
            state
                .registers
                .set(self.base, self.site.output, Value::unit());
        }
        // SAFETY: both original identities are live, unprojected, and
        // exclusive. The matching binding was dropped, the result slot
        // is dead, and neither frame could publish the array elsewhere.
        unsafe {
            state.heap.free(backing);
            state.heap.free(owner);
        }
        Some(())
    }
}
