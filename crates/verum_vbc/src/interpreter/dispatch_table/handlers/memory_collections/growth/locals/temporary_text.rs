//! A single fresh inline text, moved out of a fresh variant and borrowed
//! by an append builder. This ledger is strictly narrower than the byte
//! descriptor proof. Any missing edge, suspension, error or nested dispatch
//! loses the permission. No cleanup is inferred from a return type.
use super::{
    Allocation, FunctionId, InterpreterState, LastWire, Locals, Maybe, OBJECT_HEADER_SIZE, Reg,
    Value, eligible, slot_generation,
};
use crate::{
    TypeId,
    instruction::RegRange,
    interpreter::{
        dispatch_table::{conventions::Receiver, handlers::text_storage::TextStorage},
        heap::{ObjectFlags, TEXT_RECORD_SIZE},
        transient::ProofSlots,
    },
};
mod proof;
use proof::{Role, Site};

#[derive(Default)]
pub(super) struct Owners {
    origin: Maybe<FunctionId>,
    active: Maybe<Loan>,
    publication: LastWire<(FunctionId, u32), Site>,
    projection: LastWire<FunctionId, u32>,
    bodies: ProofSlots<(FunctionId, Role), (), 32>,
}

enum Phase {
    Variant,
    Moving(FunctionId, u32),
    Extracted,
    Building(FunctionId),
    AwaitingStore,
}

struct Loan {
    caller: FunctionId,
    site: Site,
    text: Value,
    wrapper: Value,
    allocation: Allocation,
    slot: (u32, u16),
    len: usize,
    data: usize,
    phase: Phase,
    child: Maybe<Slice>,
    expecting_getter: bool,
    high: usize,
}

struct Slice {
    id: FunctionId,
    start: usize,
    len: usize,
    copy: Maybe<FunctionId>,
    getter: Maybe<FunctionId>,
    destination: Maybe<usize>,
}

impl Owners {
    pub(super) fn cancel(&mut self) {
        self.origin = None;
        self.active = None;
    }
    pub(super) fn departing(&self, depth: usize) -> bool {
        self.active.as_ref().is_some_and(|p| {
            depth <= 2
                || depth == 3 && p.child.is_some()
                || depth == 4 && p.child.as_ref().is_some_and(|c| c.copy.is_some())
                || depth == 5 && p.child.as_ref().is_some_and(|c| c.getter.is_some())
        })
    }
    pub(super) fn begin(&mut self, depth: usize) {
        if depth == 4
            && let Some(p) = self.active.as_mut()
            && p.child.as_ref().is_some_and(|c| c.copy.is_some())
        {
            p.expecting_getter = true;
        }
    }
    pub(super) fn end(&mut self) {
        if self.active.as_ref().is_some_and(|p| p.expecting_getter) {
            self.cancel();
        }
    }
}

impl Loan {
    fn issue(state: &mut InterpreterState, wrapper: Value, text: Value) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        if state.call_stack.depth() != 1
            || frame.reg_base != 0
            || !frame.parameter_convention_checked
            || !eligible(state, frame.function)
            || frame.operand_end != u32::MAX
            || state.transient.local_lists.text_origin() != Some(frame.function)
            || state.registers.top() != usize::from(frame.reg_count)
            || !wrapper.is_regular_ptr()
            || !text.is_regular_ptr()
        {
            return None;
        }
        let site = state.transient.local_lists.text.publication.resolve(
            &state.module,
            (frame.function, frame.pc),
            |module, (id, pc)| {
                let crate::drop_plan::DropPlan::Text =
                    crate::drop_plan::build(module, &crate::TypeRef::Concrete(TypeId::TEXT))
                        .ok()?
                else {
                    return None;
                };
                proof::caller(module, id, pc)
            },
        )?;
        if site.owner.0 >= frame.reg_count
            || !state.get_reg(site.owner).is_unit()
            || frame.receiver_may_be_borrowed(site.owner)
            || !state
                .registers
                .no_slot_refs(frame.reg_base, [site.owner, site.variant])
        {
            return None;
        }
        let storage = TextStorage::checked(state, text).ok()?;
        let owner = Allocation::issued(&storage.object);
        let len = storage.len;
        let data = storage.data.addr();
        let p = Self {
            slot: slot_generation(state, 0, site.owner)?,
            caller: frame.function,
            site,
            text,
            wrapper,
            allocation: owner,
            len,
            data,
            phase: Phase::Variant,
            child: None,
            expecting_getter: false,
            high: state.registers.top(),
        };
        p.intact(state)?;
        let start = wrapper.as_ptr::<u8>().addr();
        let variant = start..=start.checked_add(OBJECT_HEADER_SIZE + 16)?;
        if !state.ambient_roots_disjoint(|a| !variant.contains(&a)) {
            return None;
        }
        Some(p)
    }

    fn intact(&self, state: &InterpreterState) -> Maybe<TextStorage> {
        let backing = TextStorage::checked(state, self.text).ok()?;
        let h = backing.object.header();
        let a = &self.allocation;
        let range = a.address..=self.data.checked_add(self.len)?;
        if h.flags != ObjectFlags::TEXT_INLINE
            || h.generation != a.generation
            || h.epoch != a.epoch
            || h.refcount != 1
            || h.type_id != TypeId::TEXT
            || backing.object.as_ptr().addr() != a.address
            || backing.capacity != 0
            || backing.len != self.len
            || self.len == 0
            || h.size as usize != TEXT_RECORD_SIZE.checked_add(self.len)?
            || backing.data.addr() != self.data
            || self.data != a.address + OBJECT_HEADER_SIZE + TEXT_RECORD_SIZE
            || state.heap.has_projections(a.address)
            || !state.ambient_roots_disjoint(|address| !range.contains(&address))
            || slot_generation(state, 0, self.site.owner)? != self.slot
        {
            return None;
        }
        backing.validate_release(state).ok()?;
        Some(backing)
    }

    fn original(&self, state: &InterpreterState, v: Value) -> bool {
        let slot = state.registers.physical_slot(u32::from(self.site.owner.0));
        v.is_cbgr_regref()
            && !v.cbgr_regref_is_mut()
            && v.cbgr_regref_abs() == slot
            && v.cbgr_regref_generation() == self.slot.0
            && state.registers.get(0, self.site.owner).to_bits() == self.text.to_bits()
    }

    fn selected(
        &mut self,
        state: &mut InterpreterState,
        target: FunctionId,
        shape: Receiver,
        reg: Reg,
        receiver: Value,
        args: RegRange,
        dst: Reg,
    ) -> Maybe<()> {
        let depth = state.call_stack.depth();
        let pc = state.pc();
        let f = state.call_stack.current()?;
        if !eligible(state, target) || !eligible(state, f.function) || state.registers.top() > 1024
        {
            return None;
        }
        match (&self.phase, depth) {
            (Phase::Variant, 1)
                if f.function == self.caller
                    && shape == Receiver::Value
                    && pc == self.site.extract
                    && reg == self.site.variant
                    && dst == self.site.owner
                    && args.count == 0
                    && receiver.to_bits() == self.wrapper.to_bits() =>
            {
                let obj = state
                    .heap
                    .get_object(self.wrapper.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))?;
                let data = obj.data_slice();
                if obj.type_id() != TypeId::RESULT
                    || obj.header().refcount != 1
                    || data.len() != 16
                    || data[..4] != 0u32.to_ne_bytes()
                    || data[8..] != self.text.to_bits().to_ne_bytes()
                {
                    return None;
                }
                let resume = state.transient.local_lists.text.projection.resolve(
                    &state.module,
                    target,
                    proof::projection,
                )?;
                self.phase = Phase::Moving(target, resume);
            }
            (Phase::Extracted, 1)
                if f.function == self.caller
                    && shape == Receiver::Shared
                    && pc == self.site.observe
                    && reg == self.site.owner
                    && dst == self.site.output
                    && args.count == 1
                    && self.original(state, receiver) =>
            {
                self.intact(state)?;
                self.phase = Phase::Building(target);
            }
            (Phase::Building(root), 2)
                if *root == f.function
                    && reg == Reg(0)
                    && shape == Receiver::Shared
                    && self.original(state, receiver)
                    && args.count == 2
                    && self.child.is_none() =>
            {
                let start = usize::try_from(state.get_reg(args.start).try_as_i64()?).ok()?;
                let end = usize::try_from(
                    state
                        .get_reg(Reg(args.start.0.checked_add(1)?))
                        .try_as_i64()?,
                )
                .ok()?;
                if end > self.len {
                    return None;
                }
                self.child = Some(Slice {
                    id: target,
                    start,
                    len: end.checked_sub(start)?,
                    copy: None,
                    getter: None,
                    destination: None,
                });
            }
            (Phase::Building(_), 4)
                if self.expecting_getter
                    && shape == Receiver::Shared
                    && reg == Reg(2)
                    && self.original(state, receiver)
                    && args.count == 0 =>
            {
                let child = self.child.as_mut()?;
                if child.getter.replace(target).is_some() || child.copy != Some(f.function) {
                    return None;
                }
                self.expecting_getter = false;
            }
            _ => return None,
        }
        Some(())
    }

    fn check_exit(&mut self, state: &InterpreterState, result: Value, views: bool) -> Maybe<bool> {
        let f = state.call_stack.current()?;
        let p = state.call_stack.parent()?;
        if !eligible(state, f.function)
            || !eligible(state, p.function)
            || p.pc != f.return_pc
            || f.caller_base != p.reg_base
            || p.reg_base.checked_add(u32::from(p.reg_count))? != f.reg_base
            || f.reg_base.checked_add(u32::from(f.reg_count))? as usize != state.registers.top()
            || state.registers.top() > 1024
            || !f.parameter_convention_checked
            || f.operand_end != u32::MAX
        {
            return None;
        }
        if !matches!(self.phase, Phase::AwaitingStore) {
            self.high = self.high.max(state.registers.top());
        }
        match (&self.phase, state.call_stack.depth()) {
            (Phase::Moving(id, end), 2)
                if p.function == self.caller
                    && f.function == *id
                    && f.pc == *end
                    && f.return_reg == self.site.owner
                    && result.to_bits() == self.text.to_bits()
                    && !state.heap.contains(self.wrapper.as_ptr()) =>
            {
                self.phase = Phase::Extracted;
            }
            (Phase::Building(_), 5) => {
                // A getter can use a wider frame than its caller and the
                // later offset and span bodies. Include its actual slots.
                let child = self.child.as_mut()?;
                if child.copy != Some(p.function) || child.getter.take()? != f.function {
                    return None;
                }
            }
            (Phase::Building(root), 4) => {
                let child = self.child.as_mut()?;
                if child.copy.take()? != f.function
                    || p.function != child.id
                    || !result.is_int()
                    || self.expecting_getter
                    || child.getter.is_some()
                    || child.destination.is_none()
                    || *root == f.function
                {
                    return None;
                }
            }
            (Phase::Building(root), 3) if views && *root == p.function => {
                let child = self.child.take()?;
                if child.id != f.function
                    || child.copy.is_some()
                    || result.to_bits() == self.text.to_bits()
                {
                    return None;
                }
                if child.len == 0 && result.is_small_string() {
                    return result.as_small_string().is_empty().then_some(false);
                }
                let storage = TextStorage::checked(state, result).ok()?;
                storage.validate_release(state).ok()?;
                if storage.len != child.len
                    || child.len != 0
                        && (child.destination? != storage.data.addr()
                            || storage.capacity < child.len
                            || storage.object.header().flags != ObjectFlags::TEXT_OWNED_BUFFER)
                {
                    return None;
                }
            }
            (Phase::Building(root), 2)
                if views
                    && p.function == self.caller
                    && f.function == *root
                    && self.child.is_none()
                    && f.return_reg == self.site.output
                    && p.pc == self.site.observe
                    && self.original(state, state.get_reg(Reg(0)))
                    && state.registers.get(0, self.site.owner).to_bits() == self.text.to_bits() =>
            {
                self.phase = Phase::AwaitingStore;
            }
            (Phase::AwaitingStore, 2)
                if self.site.call
                    && p.function == self.caller
                    && f.return_reg == self.site.owner
                    && p.pc == self.site.overwrite
                    && !self.references(state, result) =>
            {
                return Some(true);
            }
            _ => return None,
        }
        Some(false)
    }

    fn references(&self, state: &InterpreterState, value: Value) -> bool {
        let range = self.allocation.address..=self.data.saturating_add(self.len);
        self.original(state, value)
            || value.to_bits() == self.text.to_bits()
            || value.is_regular_ptr() && range.contains(&value.as_ptr::<u8>().addr())
            || value
                .try_as_i64()
                .is_some_and(|n| range.contains(&(n as usize)))
    }

    // Slots above top still have readable backing words on a flat stack.
    // Erase dead copies on the successful observer return, before any
    // subsequent call can reuse part of this window. Never clear the live
    // owner's slot here: an intervening error handler may read it.
    fn scrub(&self, state: &mut InterpreterState) -> Maybe<()> {
        if !state.registers.direct_access() || self.high > 1024 {
            return None;
        }
        for i in state.reg_base()..self.high as u32 {
            let slot = Reg(i as u16);
            if self.references(state, state.registers.get(0, slot)) {
                state.registers.set(0, slot, Value::unit());
            }
        }
        Some(())
    }

    fn retire(self, state: &mut InterpreterState) -> Maybe<()> {
        if !matches!(self.phase, Phase::AwaitingStore)
            || !state.registers.direct_access()
            || state.registers.get(0, self.site.owner).to_bits() != self.text.to_bits()
            || state.transient.local_lists.text_origin() != Some(self.caller)
            || !eligible(state, self.caller)
        {
            return None;
        }
        for i in 0..state.registers.top() {
            let reg = Reg(i as u16);
            if reg != self.site.owner && self.references(state, state.registers.get(0, reg)) {
                return None;
            }
        }
        let storage = self.intact(state)?;
        let range = self.allocation.address..=self.data.checked_add(self.len)?;
        if state.cbgr_mutable_ptrs.iter().any(|a| range.contains(a))
            || state
                .cbgr_ref_creation_epoch
                .keys()
                .any(|a| range.contains(a))
            || state.cbgr_bridge_extents.contains_key(&self.data)
        {
            return None;
        }
        // Both incoming paths have a replacement ready and no further
        // fallible instruction before it is stored. No earlier side exit
        // (including a caught allocation failure) can observe a cleared slot.
        let r = self.site.owner;
        let slot = state.registers.physical_slot(u32::from(r.0));
        state.registers.set(0, r, Value::unit());
        state.registers.bump_generation(slot);
        storage.destroy(state).ok()
    }
}

impl Locals {
    pub(super) fn text_origin(&self) -> Maybe<FunctionId> {
        self.closed.or(self.text.origin)
    }

    // Synchronous argument evaluation may run a nested VM *before*
    // the allocation exists. Retain only the history of the suspended
    // frame, never an issued loan, a reachability result or a drop right.
    // The producer still requires the exact prefix and rechecks slots and roots.
    pub(in crate::interpreter) fn suspended_origin(
        state: &InterpreterState,
        depth: usize,
    ) -> Maybe<(FunctionId, u32, u64)> {
        let locals = &state.transient.local_lists;
        if depth == 0 || locals.text.active.is_some() {
            return None;
        }
        let id = locals.text_origin()?;
        let f = state.call_stack.at(0)?;
        (f.function == id && f.reg_base == 0 && f.parameter_convention_checked)
            .then_some((id, f.pc, locals.receivers.by_value))
    }

    pub(in crate::interpreter) fn resume_origin(
        state: &mut InterpreterState,
        depth: usize,
        (id, pc, history): (FunctionId, u32, u64),
    ) {
        if state.call_stack.depth() == depth
            && state.call_stack.at(0).is_some_and(|f| {
                f.function == id && f.reg_base == 0 && f.pc == pc && f.parameter_convention_checked
            })
            && crate::interpreter::transient::verified_entry(state, id)
        {
            state.transient.local_lists.text.origin = Some(id);
            state.transient.local_lists.receivers.resume(history);
        }
    }

    pub(super) fn replacing_text(state: &mut InterpreterState, dst: Reg) -> Maybe<()> {
        let p = state.transient.local_lists.text.active.take()?;
        if !p.site.call
            && p.site.owner == dst
            && state.pc() == p.site.overwrite
            && state
                .call_stack
                .current()
                .is_some_and(|f| f.function == p.caller && f.reg_base == 0)
        {
            return p.retire(state);
        }
        None
    }
    pub(in crate::interpreter) fn fresh_text_variant(
        state: &mut InterpreterState,
        wrapper: Value,
        text: Value,
    ) {
        let receipt = Loan::issue(state, wrapper, text);
        state.transient.local_lists.text.active = receipt;
    }

    #[inline]
    pub(in crate::interpreter) fn selected_text_receiver(
        state: &mut InterpreterState,
        target: FunctionId,
        shape: Receiver,
        reg: Reg,
        receiver: Value,
        args: RegRange,
        dst: Reg,
    ) {
        if state.transient.local_lists.text.active.is_none() {
            return;
        }
        let mut p = state.transient.local_lists.text.active.take().unwrap();
        if p.selected(state, target, shape, reg, receiver, args, dst)
            .is_some()
            && (state.call_stack.depth() != 4
                || Self::text_body(state, target, Role::Getter).is_some())
        {
            state.transient.local_lists.text.active = Some(p);
        }
    }

    fn text_body(state: &mut InterpreterState, id: FunctionId, role: Role) -> Maybe<()> {
        let c = &mut state.transient.local_lists.text.bodies;
        let index = c.slot(id.0, (id, role), || proof::raw(&state.module, id, role))?;
        c.selected(index)?;
        Some(())
    }

    #[inline]
    pub(in crate::interpreter) fn check_text_call(&self, depth: usize) -> bool {
        matches!(depth, 3 | 4) && self.text.active.as_ref().is_some_and(|t| t.child.is_some())
    }

    // The ordinary call and both caches have returned to the dispatcher.
    // An intercept cannot stand in for a selected frame at a forwarding site.
    pub(in crate::interpreter) fn entered_text_call(
        state: &mut InterpreterState,
        depth: usize,
        generic: bool,
    ) {
        if state.transient.local_lists.text.active.is_none() {
            return;
        }
        if Self::check_text_target(state, depth, generic).is_none() {
            state.transient.local_lists.text.cancel();
        }
    }

    fn check_text_target(state: &mut InterpreterState, depth: usize, generic: bool) -> Maybe<()> {
        let entered = state.call_stack.depth() == depth + 1;
        let f = state.call_stack.current()?;
        let caller = if entered {
            state.call_stack.parent()?
        } else {
            f
        };
        let role = if depth == 3 {
            let Some(end) = state
                .transient
                .local_lists
                .views
                .forwarding(depth, caller.function)?
            else {
                return Some(());
            };
            if caller.pc != u32::from(end) {
                return Some(());
            }
            if generic {
                return None;
            }
            Role::Copy
        } else {
            let child = state
                .transient
                .local_lists
                .text
                .active
                .as_ref()?
                .child
                .as_ref()?;
            if child.copy != Some(caller.function) {
                return Some(());
            }
            if generic { Role::Offset } else { Role::Span }
        };
        if !entered
            || !eligible(state, f.function)
            || f.pc != 0
            || f.return_pc != caller.pc
            || state.registers.top() > 1024
        {
            return None;
        }
        let target = f.function;
        Self::text_body(state, target, role)?;
        if role == Role::Copy {
            let value = state.get_reg(Reg(2));
            let p = state.transient.local_lists.text.active.as_ref()?;
            if !p.original(state, value) {
                return None;
            }
            let c = state
                .transient
                .local_lists
                .text
                .active
                .as_mut()?
                .child
                .as_mut()?;
            if c.copy.replace(target).is_some() || c.destination.is_some() {
                return None;
            }
        }
        let p = state.transient.local_lists.text.active.as_mut()?;
        p.high = p.high.max(state.registers.top());
        Some(())
    }

    #[inline]
    pub(in crate::interpreter) fn text_copied(
        state: &mut InterpreterState,
        source: usize,
        dest: usize,
        n: usize,
    ) {
        if let Some(t) = state.transient.local_lists.text.active.as_mut()
            && let Some(child) = t.child.as_mut()
            && child.copy.is_some()
        {
            if source != t.data + child.start
                || n != child.len
                || child.destination.replace(dest).is_some()
                || child.getter.is_some()
                || state.call_stack.depth() != 5
                || !state.cbgr_bridge_extents.contains_key(&dest)
            {
                state.transient.local_lists.text.cancel();
            }
        }
    }

    pub(super) fn finish_text(state: &mut InterpreterState, result: Value, views: bool) {
        let Some(mut p) = state.transient.local_lists.text.active.take() else {
            return;
        };
        match p.check_exit(state, result, views) {
            Some(true) => {
                p.retire(state);
            }
            Some(false) => {
                if !matches!(p.phase, Phase::AwaitingStore) || p.scrub(state).is_some() {
                    state.transient.local_lists.text.active = Some(p);
                }
            }
            None => {}
        }
    }
}
