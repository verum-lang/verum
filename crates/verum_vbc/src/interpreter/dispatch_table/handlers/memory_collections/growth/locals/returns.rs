//! A fixed array can cross a verified direct return. Its constructor
//! temporary and its caller-side binding are distinct lifetimes. Preserve
//! the original pair until both have ended, even across loop iterations.
use super::{
    Allocation, ArrayAccess, FunctionId, InterpreterState, List, Locals, Maybe, Object, Reg, Value,
    live_array, live_array_storage, slot_generation,
};
use crate::interpreter::registers::after_typed_drop;
use crate::{
    TypeId, TypeRef,
    instruction::RegRange,
    interpreter::transient::{ProofSlots, ReturnPlan},
};

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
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

#[derive(Clone, Copy, Eq, PartialEq)]
enum Lifetime {
    Binding,
    Dropped,
    // The binding's own DropTyped and generation have been witnessed at
    // cleanup, while this exact output slot still held the original value.
    Temporary((u32, u16)),
    // The binding's retirement and the end of the result temporary
    // have both been observed. A confined reader still names this pair.
    Reader,
}

struct Ticket {
    site: Site,
    base: u32,
    binding: Reg,
    generation: (u32, u16),
    slot: (u32, u16),
    producer_local: Maybe<(Reg, (u32, u16))>,
    after_ret: u32,
    after_cleanup: Maybe<u32>,
    owner: Allocation,
    backing: Allocation,
    capacity: usize,
    length: usize,
    value: Value,
    reader: Maybe<(Reg, (u32, u16))>,
    lifetime: Lifetime,
}

#[derive(Default)]
pub(super) struct Returns {
    cache: ProofSlots<Site, ReturnPlan, SITES>,
    building: usize,
    pending: Maybe<Ticket>,
    depth: usize,
    // Ordered by depth. Several independent sites can have live results
    // in one frame. They share the same fixed bound with suspended frames.
    held: List<(usize, Ticket)>,
    awaiting: bool,
}

fn eligible(state: &InterpreterState, function: FunctionId) -> bool {
    crate::interpreter::transient::verified_return(state, function)
        && super::super::ordinary_execution(state)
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
            // The verified function IDs form a dense prefix. Check both
            // frames before accessing the cache, then the full plan below.
            || !eligible(state, FunctionId(site.producer.0.max(site.caller.0)))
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
        if let Some(floor) = state.transient.host.floor()
            && (depth - 1 <= floor
                || !state.registers.no_slot_refs(frame.reg_base, [root]))
        {
            return None;
        }
        let active = &mut state.transient.local_lists.returned;
        if active.pending.is_some() || active.awaiting || active.depth > depth - 1 {
            return None;
        }
        let hint = site.caller.0.wrapping_mul(31) ^ site.resume ^ site.after_new.rotate_left(3);
        let index = active.cache.slot(hint, site, || {
            ReturnPlan::prove(
                &state.module,
                site.producer,
                root,
                site.after_new,
                site.caller,
                site.resume,
                site.output,
            )
        })?;
        let (saved, plan) = state.transient.local_lists.returned.cache.selected(index)?;
        if *saved != site || plan.binding.0 >= parent.reg_count || !plan.permitted(state) {
            return None;
        }
        if state.transient.host.floor().is_some()
            && (!state.registers.no_slot_refs(parent.reg_base, [site.output, plan.binding])
                || plan.producer_local.is_some_and(|local| !state.registers.no_slot_refs(frame.reg_base, [local]))
                || plan.reader.is_some_and(|reader| !state.registers.no_slot_refs(parent.reg_base, [reader])))
        {
            return None;
        }
        // Do not let a different return site replace either alias. Only
        // the very same site can discharge a previous result on delivery.
        for (_, old) in state
            .transient
            .local_lists
            .returned
            .held
            .iter()
            .rev()
            .take_while(|(d, _)| *d == depth - 1)
        {
            let slots = [old.binding, old.site.output];
            if old.site != site && (slots.contains(&plan.binding) || slots.contains(&site.output)) {
                return None;
            }
        }
        let ticket = Ticket {
            site,
            base: parent.reg_base,
            binding: plan.binding,
            generation: slot_generation(state, parent.reg_base, plan.binding)?,
            slot: slot_generation(state, frame.reg_base, root)?,
            producer_local: plan.producer_local.and_then(|reg| {
                slot_generation(state, frame.reg_base, reg).map(|stamp| (reg, stamp))
            }),
            after_ret: plan.after_ret,
            after_cleanup: plan.after_cleanup,
            owner: Allocation::issued(owner),
            backing: Allocation::issued(backing),
            capacity,
            length: plan.length,
            value: state.get_reg(root),
            reader: match plan.reader {
                Some(r) if r.0 < parent.reg_count => {
                    Some((r, slot_generation(state, parent.reg_base, r)?))
                }
                Some(_) => return None,
                None => None,
            },
            lifetime: Lifetime::Binding,
        };
        let active = &mut state.transient.local_lists.returned;
        active.pending = Some(ticket);
        active.building = depth;
        Some(())
    }

    /// Hand off a private fixed-length scalar array constructed and returned by
    /// a whole-function native JIT execution to the caller frame's `Returns`
    /// tracker using the exact same `ReturnPlan` proof and replacement rules as
    /// Tier-0 (`Returns::finish`).
    pub(crate) fn handoff_native_returned_array(
        state: &mut InterpreterState,
        root: Reg,
        after_new: u32,
        capacity: usize,
        owner: &Object,
        backing: &Object,
        result: Value,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let f = state.module.get_function(frame.function)?;
        let TypeRef::Array { length, .. } = &f.return_type else {
            return None;
        };
        let parent = state.call_stack.parent()?;
        let depth = state.call_stack.depth();
        let parent_depth = depth.checked_sub(1)?;
        let site = Site {
            producer: frame.function,
            root,
            after_new,
            caller: parent.function,
            resume: frame.return_pc,
            output: frame.return_reg,
        };
        if *length > capacity as u64
            || !eligible(state, FunctionId(site.producer.0.max(site.caller.0)))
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
            || !matches!(backing.type_id(), TypeId::LIST | TypeId::UNIT)
        {
            return None;
        }
        if let Some(floor) = state.transient.host.floor()
            && (parent_depth <= floor
                || !state.registers.no_slot_refs(frame.reg_base, [root]))
        {
            return None;
        }
        let active = &mut state.transient.local_lists.returned;
        if active.pending.is_some() || active.awaiting || active.depth > parent_depth {
            return None;
        }
        let hint = site.caller.0.wrapping_mul(31) ^ site.resume ^ site.after_new.rotate_left(3);
        let index = active.cache.slot(hint, site, || {
            ReturnPlan::prove(
                &state.module,
                site.producer,
                root,
                site.after_new,
                site.caller,
                site.resume,
                site.output,
            )
        })?;
        let (saved, plan) = state.transient.local_lists.returned.cache.selected(index)?;
        if *saved != site || plan.binding.0 >= parent.reg_count || !plan.permitted(state) {
            return None;
        }
        if state.transient.host.floor().is_some()
            && (!state.registers.no_slot_refs(parent.reg_base, [site.output, plan.binding])
                || plan.producer_local.is_some_and(|local| {
                    !state.registers.no_slot_refs(frame.reg_base, [local])
                })
                || plan.reader.is_some_and(|reader| {
                    !state.registers.no_slot_refs(parent.reg_base, [reader])
                }))
        {
            return None;
        }
        for (_, old) in state
            .transient
            .local_lists
            .returned
            .held
            .iter()
            .rev()
            .take_while(|(d, _)| *d == parent_depth)
        {
            let slots = [old.binding, old.site.output];
            if old.site != site && (slots.contains(&plan.binding) || slots.contains(&site.output)) {
                return None;
            }
        }
        let owner_alloc = Allocation::issued(owner);
        let backing_alloc = Allocation::issued(backing);
        live_array(
            state,
            (&owner_alloc, &backing_alloc),
            capacity,
            plan.length,
            result,
            Value::unit(),
            ArrayAccess::Direct,
        )?;
        let ticket = Ticket {
            site,
            base: parent.reg_base,
            binding: plan.binding,
            generation: slot_generation(state, parent.reg_base, plan.binding)?,
            slot: slot_generation(state, frame.reg_base, root)?,
            producer_local: plan.producer_local.and_then(|reg| {
                slot_generation(state, frame.reg_base, reg).map(|stamp| (reg, stamp))
            }),
            after_ret: plan.after_ret,
            after_cleanup: plan.after_cleanup,
            owner: owner_alloc,
            backing: backing_alloc,
            capacity,
            length: plan.length,
            value: result,
            reader: match plan.reader {
                Some(r) if r.0 < parent.reg_count => {
                    Some((r, slot_generation(state, parent.reg_base, r)?))
                }
                Some(_) => return None,
                None => None,
            },
            lifetime: Lifetime::Binding,
        };
        let active = &mut state.transient.local_lists.returned;
        if let Some((_, prior)) = active
            .held
            .iter_mut()
            .rev()
            .take_while(|(d, _)| *d == parent_depth)
            .find(|(_, t)| t.lifetime != Lifetime::Reader && t.site == ticket.site)
        {
            let previous = std::mem::replace(prior, ticket);
            if previous.release(state, parent_depth, result, false).is_some() {
                Returns::retain_reader(state, parent_depth, result, previous);
            }
        } else if active.held.len() < MAX_HELD && active.held.try_reserve_exact(1).is_ok() {
            active.depth = parent_depth;
            active.held.push((parent_depth, ticket));
        }
        Some(())
    }
}

impl Returns {
    pub(super) fn interrupt(&mut self) {
        self.held.clear();
        self.pending = None;
        self.depth = 0;
        self.building = 0;
        self.awaiting = false;
    }

    pub(super) fn unresolved_call(&mut self, depth: usize) {
        if self.depth == depth {
            // The current caller may expose either alias through an
            // implicit operand. Earlier frames are still suspended.
            while self.held.last().is_some_and(|(d, _)| *d == depth) {
                self.held.pop();
            }
            self.depth = self.held.last().map_or(0, |(d, _)| *d);
            self.awaiting = false;
        }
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
            && let Some((_, t)) = self
                .held
                .iter_mut()
                .rev()
                .take_while(|(d, _)| *d == depth)
                .find(|(_, t)| t.lifetime != Lifetime::Reader && t.binding == reg)
        {
            t.lifetime = if t.value == value && t.length as u64 == length {
                Lifetime::Dropped
            } else {
                Lifetime::Binding
            };
        }
    }

    #[inline]
    pub(super) fn departing(&self, depth: usize) -> bool {
        self.depth == depth || self.building == depth
    }

    // A graph leaf can read only its explicit scalar input window and
    // publish only its scalar result. Preserve this frame's original
    // constructor ticket unmodified, including on a failed speculation.
    // Neither a caller holding a delivered array nor an unresolved method
    // has that guarantee.
    pub(super) fn suspends_constructor(
        &self,
        state: &InterpreterState,
        depth: usize,
        args: RegRange,
        dst: Reg,
    ) -> bool {
        if depth < 2 || self.building != depth || self.depth >= depth || self.awaiting {
            return false;
        }
        let (Some(ticket), Some(frame), Some(parent)) = (
            self.pending.as_ref(),
            state.call_stack.current(),
            state.call_stack.parent(),
        ) else {
            return false;
        };
        let Some((local, stamp)) = ticket.producer_local else {
            return false;
        };
        let root = ticket.site.root;
        if frame.function != ticket.site.producer
            || frame.caller_base != ticket.base
            || frame.return_pc != ticket.site.resume
            || frame.return_reg != ticket.site.output
            || parent.function != ticket.site.caller
            || parent.reg_base != ticket.base
            || parent.pc != ticket.site.resume
            || !eligible(state, frame.function)
            || root.0 >= frame.reg_count
            || local.0 >= frame.reg_count
            || slot_generation(state, frame.reg_base, root) != Some(ticket.slot)
            || slot_generation(state, frame.reg_base, local) != Some(stamp)
            || state.get_reg(root) != ticket.value
            || state.get_reg(local) != ticket.value
            || dst == root
            || dst == local
            || args.iter().any(|reg| reg == root || reg == local)
        {
            return false;
        }
        // A body can write through the binding between calls. Revalidate
        // both allocation identities and the absence of projected borrows
        // without traversing the array. The complete transfer checks remain
        // mandatory at Ret and at the end of the caller's binding lifetime.
        live_array_storage(
            state,
            &ticket.owner,
            &ticket.backing,
            ticket.capacity,
            ticket.length,
            ticket.value,
            state.get_reg(dst),
        )
        .is_some()
    }

    pub(super) fn after_cleanup(
        state: &mut InterpreterState,
        depth: usize,
        exit: Maybe<&super::terminal::Exit>,
    ) {
        let active = &state.transient.local_lists.returned;
        if active.depth != depth || active.awaiting {
            return;
        }
        for i in (0..active.held.len()).rev() {
            let (d, ticket) = &state.transient.local_lists.returned.held[i];
            if *d != depth {
                break;
            }
            // A confined reader can outlive cleanup. Wait for a successful
            // return into the same output or the end of the entire frame.
            if ticket.reader.is_none()
                && matches!(ticket.lifetime, Lifetime::Dropped | Lifetime::Temporary(_))
                && match exit {
                    None => ticket.after_cleanup == Some(state.pc()) || ticket.overwritten(state),
                    Some(exit) => exit.permits(
                        state,
                        ticket.site.output,
                        &ticket.owner,
                        &ticket.backing,
                        ticket.capacity,
                    ),
                }
                && state
                    .registers
                    .no_slot_refs(state.reg_base(), [ticket.site.output, ticket.binding])
            {
                let active = &mut state.transient.local_lists.returned;
                let (_, ticket) = active.held.remove(i);
                active.depth = active.held.last().map_or(0, |(d, _)| *d);
                ticket.release(state, depth, Value::unit(), false);
            } else if exit.is_none()
                && ticket.reader.is_none()
                && ticket.lifetime == Lifetime::Dropped
                && let Some(stamp) = ticket.temporary(state)
            {
                // The output is observable at this checkpoint. Do not
                // clear, release or modify either register here.
                state.transient.local_lists.returned.held[i].1.lifetime =
                    Lifetime::Temporary(stamp);
            }
        }
    }

    pub(super) fn finish(state: &mut InterpreterState, depth: usize, result: Value) {
        let active = &mut state.transient.local_lists.returned;
        if active.depth == depth {
            if active.awaiting {
                active.interrupt();
                return;
            }
            while state.transient.local_lists.returned.depth == depth {
                let active = &mut state.transient.local_lists.returned;
                let Some((_, ticket)) = active.held.pop() else {
                    active.depth = 0;
                    break;
                };
                active.depth = active.held.last().map_or(0, |(d, _)| *d);
                ticket.release(state, depth, result, true);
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
        let parent = depth - 1;
        if let Some((_, prior)) = active
            .held
            .iter_mut()
            .rev()
            .take_while(|(d, _)| *d == parent)
            .find(|(_, t)| t.lifetime != Lifetime::Reader && t.site == ticket.site)
        {
            let previous = std::mem::replace(prior, ticket);
            if previous.release(state, parent, result, false).is_some() {
                Self::retain_reader(state, parent, result, previous);
            }
        } else if active.held.len() < MAX_HELD && active.held.try_reserve_exact(1).is_ok() {
            active.depth = parent;
            active.held.push((parent, ticket));
        }
    }

    // Each additional live result uses one of the existing bounded slots.
    // An overwrite of the reader ends the old loan, even when its original
    // binding and output have since been reused by later iterations.
    fn retain_reader(
        state: &mut InterpreterState,
        depth: usize,
        result: Value,
        mut reader: Ticket,
    ) {
        reader.lifetime = Lifetime::Reader;
        let active = &mut state.transient.local_lists.returned;
        if let Some((_, old)) = active
            .held
            .iter_mut()
            .rev()
            .take_while(|(d, _)| *d == depth)
            .find(|(_, t)| t.lifetime == Lifetime::Reader && t.site == reader.site)
        {
            // The reader now holds the new identity. Only retire its old
            // allocation after verifying that the old bits are gone.
            let old = std::mem::replace(old, reader);
            old.release(state, depth, result, false);
        } else if active.held.len() < MAX_HELD && active.held.try_reserve_exact(1).is_ok() {
            active.held.push((depth, reader));
        }
    }
}

impl Ticket {
    fn temporary(&self, state: &InterpreterState) -> Maybe<(u32, u16)> {
        let frame = state.call_stack.current()?;
        if frame.reg_base != self.base
            || frame.function != self.site.caller
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || !state.get_reg(self.binding).is_unit()
            || state.get_reg(self.site.output).to_bits() != self.value.to_bits()
            || slot_generation(state, self.base, self.binding)?
                != after_typed_drop(self.generation, true)?
            || !state.registers.no_slot_refs(self.base, [self.site.output, self.binding])
        {
            return None;
        }
        live_array_storage(
            state, &self.owner, &self.backing, self.capacity, self.length,
            self.value, Value::unit(),
        )?;
        slot_generation(state, self.base, self.site.output)
    }

    // A later scope can establish actual overwrite even if the original
    // scope ended with the temporary still live. The binding was consumed
    // by its own DropTyped. Neither slot nor any other live register may
    // still contain the old owner or backing. Release will recheck the
    // binding generation, both allocation identities and all projections.
    fn overwritten(&self, state: &InterpreterState) -> bool {
        let slots = &state.registers;
        if state.reg_base() != self.base
            || slots.top() > 1024
            || slots.get(self.base, self.site.output).to_bits() == self.value.to_bits()
            || slots.get(self.base, self.binding).to_bits() == self.value.to_bits()
        {
            return false;
        }
        (0..slots.top() as u32).all(|i| {
            let value = slots.get_absolute(i);
            !value.is_regular_ptr()
                || ![self.owner.address, self.backing.address]
                    .contains(&value.as_ptr::<u8>().addr())
        })
    }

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
        live_array(
            state,
            (&self.owner, &self.backing),
            self.capacity,
            self.length,
            self.value,
            result,
            ArrayAccess::Direct,
        )
    }

    // Some(()) transfers the last remaining loan to the reader. None
    // covers both a completed retirement and a revoked permission to free.
    fn release(
        &self,
        state: &mut InterpreterState,
        depth: usize,
        result: Value,
        leaving: bool,
    ) -> Maybe<()> {
        let frame = state.call_stack.at(depth - 1)?;
        if let Some(floor) = state.transient.host.floor()
            && (depth <= floor || !state.registers.no_slot_refs(self.base, [self.site.output, self.binding]))
        {
            return None;
        }
        if self.lifetime == Lifetime::Binding
            || !eligible(state, self.site.caller)
            || frame.function != self.site.caller
            || frame.reg_base != self.base
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || state.registers.get(self.base, self.binding).to_bits() == self.value.to_bits()
        {
            return None;
        }
        let output_live = state.registers.get(self.base, self.site.output) == self.value;
        if self.lifetime == Lifetime::Reader {
            // The old binding generation no longer describes this loan.
            // Never clear the output of a different lifetime.
            if self.reader.is_none() || output_live {
                return None;
            }
        } else {
            let current = slot_generation(state, self.base, self.binding)?;
            let dropped = after_typed_drop(self.generation, true)?;
            if current != dropped {
                // A subsequent use of the already retired binding may have
                // consumed its own generation. Require the observed transfer,
                // the same epoch and a real overwrite of the last temporary
                // with its exact original stamp. Recheck every current slot.
                let Lifetime::Temporary(stamp) = self.lifetime else {
                    return None;
                };
                if current.1 != dropped.1
                    || current.0 <= dropped.0
                    || slot_generation(state, self.base, self.site.output)? != stamp
                    || !self.overwritten(state)
                    || !state.registers.no_slot_refs(self.base, [self.site.output, self.binding])
                {
                    return None;
                }
            }
        }
        let (owner, backing) = self.storage(state, result)?;
        if let Some((reg, stamp)) = self.reader {
            if reg.0 >= frame.reg_count
                || slot_generation(state, self.base, reg)? != stamp
                || !state.registers.no_slot_refs(self.base, [reg])
            {
                return None;
            }
            if state.registers.get(self.base, reg).to_bits() == self.value.to_bits() {
                if !leaving {
                    // The successful delivery will replace the temporary
                    // immediately. The reader must survive that write.
                    return Some(());
                }
                state.registers.set(self.base, reg, Value::unit());
            }
        }
        if output_live {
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
        None
    }
}
