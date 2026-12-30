//! Track private sums by frame and register. Returning from an inner frame
//! resumes the outer proof. Nonlocal exits revoke the entire stack through
//! the frame-local interruption hooks.
use super::{InterpreterState, List, Maybe, Ticket, Value, Watch, eligible};
use crate::interpreter::dispatch_table::handlers::cbgr_helpers::checked_operand_generation;
use crate::{
    instruction::{Reg, RegRange},
    module::FunctionId,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

const MAX_PENDING: usize = 8;
type Receipt = (Ticket, (u32, u16));

struct Entry {
    depth: usize,
    pending: Receipt,
}

#[derive(Default)]
pub(in crate::interpreter) struct Deferred {
    pub(in crate::interpreter) depth: usize,
    entries: List<Entry>,
    awaiting_method: bool,
    // Separate from Sites::active. This permits only a real step owner
    // in one synchronous destructor, never an arbitrary callback or
    // another optimization. Locals::interrupt clears it with the receipts.
    glue: Maybe<(usize, FunctionId, u32)>,
}

impl Deferred {
    pub(in crate::interpreter) fn begin_glue(state: &mut InterpreterState, depth: usize) {
        let Some(frame) = state.call_stack.current() else {
            return;
        };
        if depth > 0
            && state.call_stack.depth().checked_sub(1) == Some(depth)
            && !state.transient.active
            && super::unobserved(state)
            && frame.pc == 0
            && frame.return_reg == Reg(0)
            && state.pending_drops.is_empty()
            && state.pending_deref_receiver.is_none()
            && state.pending_call_witness.is_none()
        {
            state.transient.local_lists.deferred.glue =
                Some((depth, frame.function, frame.reg_base));
        }
    }

    pub(super) fn glue_owner(state: &InterpreterState, above: usize) -> bool {
        let Some((at, owner, base)) = state.transient.local_lists.deferred.glue else {
            return false;
        };
        state.call_stack.depth().checked_sub(above + 1) == Some(at)
            && state.call_stack.at(at).is_some_and(|f| {
                f.function == owner && f.reg_base == base && f.parameter_convention_checked
            })
            && state.pending_drops.is_empty()
            && super::unobserved(state)
    }

    // The synchronous caller's r0 is scratch. Only a strict ancestor can
    // remain untouched, and only after all its indirect operands resolved.
    fn ancestor_pc(&self, state: &InterpreterState, depth: usize) -> Maybe<u32> {
        if self.depth == 0
            || self.depth >= depth
            || self.awaiting_method
            || self.entries.is_empty()
            || !eligible(state)
            || !state.config.cbgr_enabled
            || !state.pending_drops.is_empty()
            || state.pending_deref_receiver.is_some()
            || state.config.trace_enabled
            || state.task_may_suspend
            || state.turn_yielded
            || state.hessian_input.is_some()
        {
            return None;
        }
        let frame = state.call_stack.at(self.depth - 1)?;
        if !frame.parameter_convention_checked || frame.operand_end != u32::MAX {
            return None;
        }
        for entry in &self.entries {
            let (t, version) = entry.pending;
            if entry.depth != self.depth
                || !t.methods.borrowed_pair
                || t.caller != frame.function
                || t.base != frame.reg_base
                || t.result.0 >= frame.reg_count
                || frame.receiver_may_be_borrowed(t.result)
            {
                return None;
            }
            let slot = t.base.checked_add(u32::from(t.result.0))?;
            if !state.registers.is_live_slot(slot)
                || state.registers.get_generation_epoch(slot) != version
                || state.registers.get(t.base, t.result).to_bits() != t.bits
            {
                return None;
            }
        }
        Some(frame.pc)
    }

    pub(in crate::interpreter) fn enter_dispatch(
        state: &mut InterpreterState,
        depth: usize,
        synchronous: bool,
    ) -> (bool, Maybe<u32>) {
        let mut parked = None;
        let mut pc = None;
        if synchronous && state.call_stack.depth().checked_sub(1) == Some(depth) {
            pc = state
                .transient
                .local_lists
                .deferred
                .ancestor_pc(state, depth);
            if pc.is_some() {
                parked = Some(std::mem::take(&mut state.transient.local_lists.deferred));
            }
        }
        let enabled = state.transient.enter(depth, &state.module);
        // Keep the receipts in the ordinary interruptible store for the
        // entire run. A catch, reset or another entry revokes them there.
        if let Some(parent) = parked {
            state.transient.local_lists.deferred = parent;
        }
        (enabled, pc)
    }

    pub(in crate::interpreter) fn leave_dispatch(
        state: &mut InterpreterState,
        depth: usize,
        enabled: bool,
        pc: Maybe<u32>,
        returned: bool,
    ) {
        let parked = (pc.is_some() && returned && state.call_stack.depth() == depth)
            .then(|| std::mem::take(&mut state.transient.local_lists.deferred));
        state.transient.leave(enabled);
        if let Some(parent) = parked
            && parent.ancestor_pc(state, depth) == pc
        {
            state.transient.local_lists.deferred = parent;
        }
    }

    /// An unwind revokes normal-path permissions. A witnessed projection
    /// whose full proof covered every handler may retain its *obligation*
    /// in the surviving frame. Nothing is freed here. After GetException,
    /// replacement or return must still validate the exact live owner.
    #[cold]
    pub(in crate::interpreter) fn resume_caught(mut self, state: &mut InterpreterState) {
        use crate::interpreter::state::PendingException;
        if self.entries.is_empty()
            || self.awaiting_method
            || self.depth != state.call_stack.depth()
            || state.task_may_suspend
            || state.turn_yielded
            || state.transient.module.as_ptr() != std::sync::Arc::as_ptr(&state.module)
        {
            return;
        }
        let Some(frame) = state.call_stack.current() else {
            return;
        };
        let Some(caller) = state.module.get_function(frame.function) else {
            return;
        };
        if !super::consumer::handler_root(&state.module, caller, state.pc() as usize) {
            return;
        }
        self.entries.retain(|entry| {
            let (t, _) = entry.pending;
            entry.depth == self.depth
                && t.caller == frame.function
                && t.base == frame.reg_base
                && t.methods.witnessed
                && t.methods.deferred
                && t.arity == 1
                && t.absent_handler.is_none()
                && t.methods.skip_edge.is_none()
                && match &state.current_exception {
                    Some(PendingException::Thrown(v)) => {
                        v.to_bits() != t.bits && !v.is_cbgr_regref()
                    }
                    Some(PendingException::RuntimePanic(_)) => true,
                    None => false,
                }
        });
        if !self.entries.is_empty() {
            state.transient.local_lists.deferred = self;
        }
    }

    fn checked(state: &InterpreterState, t: Ticket) -> Maybe<(u32, u16)> {
        Self::checked_at(state, t, state.call_stack.current()?)
    }

    fn checked_at(
        state: &InterpreterState,
        t: Ticket,
        frame: &crate::interpreter::stack::CallFrame,
    ) -> Maybe<(u32, u16)> {
        if !(eligible(state) || t.methods.witnessed && Self::glue_owner(state, 0))
            || state.config.trace_enabled
            || state.task_may_suspend
            || state.turn_yielded
            || state.hessian_input.is_some()
            || !frame.parameter_convention_checked
            || frame.function != t.caller
            || frame.reg_base != t.base
            || t.result.0 >= frame.reg_count
            || (t.methods.check_receiver && frame.receiver_may_be_borrowed(t.result))
            || frame.operand_end != u32::MAX
            || !t
                .direct_operands
                .permitted(state, t.caller, frame.operand_end)
        {
            return None;
        }
        let logical = t.base.checked_add(u32::from(t.result.0))?;
        if logical as usize >= state.registers.top() {
            return None;
        }
        let slot = state.registers.physical_slot(logical);
        if t.methods.witnessed
            && (!state.config.cbgr_enabled
                || state.method_profile.is_some()
                || state.pending_deref_receiver.is_some()
                || state.pending_call_witness.is_some()
                || slot != logical
                || state.registers.top() > 1024
                || (0..state.registers.top() as u32).any(|i| {
                    let v = state.registers.get_absolute(i);
                    v.is_cbgr_regref() && v.cbgr_regref_abs() == slot
                        || i != slot && v.to_bits() == t.bits
                }))
        {
            return None;
        }
        state
            .registers
            .is_live_slot(slot)
            .then(|| state.registers.get_generation_epoch(slot))
    }

    pub(super) fn observe(state: &mut InterpreterState, ticket: Ticket) {
        let Some(slot) = Self::checked(state, ticket) else {
            return;
        };
        Self::register(state, ticket, slot);
    }

    pub(super) fn terminal(state: &mut InterpreterState, t: Ticket, value: Value) {
        if t.arity == 0 && Self::checked(state, t).is_some() {
            super::release(state, t, value);
        }
    }

    pub(super) fn begin_arm(state: &mut InterpreterState, watch: Watch, end: u32) {
        let mut ticket = watch.ticket;
        if state.pc() != end
            || Self::checked(state, ticket) != Some(watch.slot)
            || state.get_reg(ticket.result).to_bits() != ticket.bits
        {
            return;
        }
        ticket.methods.deferred = true;
        Self::register(state, ticket, watch.slot);
    }

    fn register(state: &mut InterpreterState, ticket: Ticket, slot: (u32, u16)) {
        let depth = state.call_stack.depth();
        let active = &mut state.transient.local_lists.deferred;
        if depth == 0 || active.depth > depth {
            *active = Self::default();
            return;
        }
        if active.awaiting_method {
            // A dispatch that re-enters before selection has not proved its
            // operands. Never suspend that permission underneath a child.
            active.unresolved_call(active.depth);
            return;
        }
        // A frame can contain nested loops with different live results.
        // Only another independently proven issue for the same register
        // can witness replacement. All other receipts stay intact.
        for entry in active
            .entries
            .iter_mut()
            .rev()
            .take_while(|e| e.depth == depth)
        {
            let old = entry.pending.0;
            if old.bits == ticket.bits {
                return;
            }
            if old.result == ticket.result {
                let old = std::mem::replace(&mut entry.pending, (ticket, slot));
                Self::retire(state, old, Value::from_bits(ticket.bits));
                return;
            }
        }
        if active.entries.len() == MAX_PENDING {
            return;
        }
        if active.entries.is_empty() && active.entries.try_reserve_exact(MAX_PENDING).is_err() {
            return;
        }
        active.entries.push(Entry {
            depth,
            pending: (ticket, slot),
        });
        active.depth = depth;
    }

    pub(in crate::interpreter) fn unresolved_call(&mut self, depth: usize) {
        if self.depth == depth {
            // An unknown implicit operand can observe any slot in the caller.
            // Revoke all its permissions. Parent depths remain inaccessible
            // until the matching frame is actually back on top.
            while self
                .entries
                .last()
                .is_some_and(|entry| entry.depth == depth)
            {
                self.entries.pop();
            }
            self.depth = self.entries.last().map_or(0, |entry| entry.depth);
            self.awaiting_method = false;
        }
    }

    pub(in crate::interpreter) fn begin_method(&mut self, depth: usize, plain: bool) {
        if self.awaiting_method {
            self.unresolved_call(self.depth);
            return;
        }
        if self.depth == depth {
            if plain != self.has_witness() {
                self.awaiting_method = true;
            } else {
                self.unresolved_call(depth);
            }
        }
    }

    fn has_pair(&self) -> bool {
        self.entries
            .iter()
            .rev()
            .take_while(|e| e.depth == self.depth)
            .any(|e| e.pending.0.methods.borrowed_pair)
    }

    fn has_witness(&self) -> bool {
        self.entries
            .iter()
            .rev()
            .take_while(|e| e.depth == self.depth)
            .any(|e| e.pending.0.methods.witnessed)
    }

    /// Only a selected bytecode instance can certify the operands of a
    /// witnessed call. Intercepts, static fallback, implicit arguments and
    /// redispatch never acquire this permission just by staging types.
    pub(in crate::interpreter) fn selected_witness(
        state: &mut InterpreterState,
        target: FunctionId,
        receiver: Reg,
        args: RegRange,
        dst: Reg,
        witnesses: &[TypeRef],
    ) {
        let active = &state.transient.local_lists.deferred;
        let depth = state.call_stack.depth();
        if active.depth != depth || !active.awaiting_method || !active.has_witness() {
            return;
        }
        let Some(f) = state.module.get_function(target) else {
            return;
        };
        if target.0 as usize >= state.transient.verified
            || f.id != target
            || f.params.len() != 1 + usize::from(args.count)
            || f.params.len() > usize::from(f.register_count)
            || f.bytecode_length == 0
            || f.intrinsic_name.is_some()
            || !f.contexts.is_empty()
            || f.closure_capture_count.is_some()
            || f.is_generator
            || f.is_gpu_only
            || witnesses.is_empty()
            // A compact sidecar binds by declaration order. A longer
            // legacy vector is indexed by ID. Neither may leave a hole.
            || witnesses.len() < f.type_params.len()
            || (witnesses.len() > f.type_params.len()
                && f.type_params.iter().any(|p| usize::from(p.id.0) >= witnesses.len()))
            || !witnesses.iter().all(crate::mono::is_concrete_type)
            || args.count == 0
        {
            return;
        }
        for entry in active.entries.iter().rev().take_while(|e| e.depth == depth) {
            let (t, slot) = entry.pending;
            if !t.methods.witnessed
                || t.result == receiver
                || t.result == dst
                || t.result.0 >= args.start.0
                || Self::checked(state, t) != Some(slot)
                || state.get_reg(t.result).to_bits() != t.bits
            {
                return;
            }
        }
        state.transient.local_lists.deferred.awaiting_method = false;
    }

    pub(in crate::interpreter) fn expecting_pair(&self, depth: usize) -> bool {
        self.depth == depth && self.awaiting_method && self.has_pair()
    }

    // A cache hit skips the ordinary begin/end hooks. It establishes only
    // numeric operands and must not satisfy a borrowed-call obligation.
    #[inline]
    pub(in crate::interpreter) fn cached_numeric(&mut self, depth: usize) {
        if self.depth == depth && (self.has_pair() || self.has_witness()) {
            self.unresolved_call(depth);
        }
    }

    /// Only called by the resolved source branch, with this invocation's
    /// actual operand registers. Refusal leaves end_method to revoke it.
    pub(in crate::interpreter) fn selected_pair(
        state: &mut InterpreterState,
        target: FunctionId,
        receiver: Reg,
        args: RegRange,
        dst: Reg,
    ) {
        if Self::check_pair(state, target, receiver, args, dst).is_some() {
            state.transient.local_lists.deferred.awaiting_method = false;
        }
    }

    fn check_pair(
        state: &InterpreterState,
        target: FunctionId,
        receiver: Reg,
        args: RegRange,
        dst: Reg,
    ) -> Maybe<()> {
        let depth = state.call_stack.depth();
        let active = &state.transient.local_lists.deferred;
        if !active.expecting_pair(depth)
            || !eligible(state)
            || !state.config.cbgr_enabled
            || args.count != 1
            || state.method_profile.is_some()
            || state.pending_call_witness.is_some()
            || state.pending_deref_receiver.is_some()
        {
            return None;
        }
        let f = state.module.get_function(target)?;
        let [first, second] = f.params.as_slice() else {
            return None;
        };
        // Frame entry classifies reference slots from the semantic
        // declaration. An immutable argument can have an erased Text ABI
        // slot, but the ABI alone cannot establish that it is borrowed.
        let [Some(receiver_type), Some(argument_type)] = f.semantic_parameter_types()? else {
            return None;
        };
        let typed = |t: &TypeRef, access: Mutability| {
            matches!(t, TypeRef::Reference { inner, mutability, tier: CbgrTier::Tier0 }
                if *mutability == access && **inner == TypeRef::Concrete(TypeId::TEXT))
        };
        if f.id != target
            || !super::verified_entry(state, target)
            || !f.source_mutates(&state.module, TypeId::TEXT)
            || f.bytecode_length == 0
            || f.register_count < 2
            || f.intrinsic_name.is_some()
            || f.is_generic
            || f.is_generator
            || f.is_gpu_only
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || !typed(receiver_type, Mutability::Mutable)
            || !typed(argument_type, Mutability::Immutable)
            || &first.type_ref != receiver_type
            || (&second.type_ref != argument_type
                && second.type_ref != TypeRef::Concrete(TypeId::TEXT))
        {
            return None;
        }
        let frame = state.call_stack.current()?;
        let pc = u16::try_from(frame.pc).ok()?;
        let slots = [receiver, args.start, dst];
        if pc == 0
            || slots.iter().any(|r| r.0 >= frame.reg_count)
            || receiver == args.start
            || receiver == dst
            || args.start == dst
        {
            return None;
        }
        // Accept direct references into this frame only. Reject unchecked
        // sentinels, forwarding and projected storage. Compare the operand
        // in its encoded generation window. The separate full-width receipt
        // for the private sum is rechecked below, including the epoch.
        let place = |r: Reg, mutable: bool| {
            let value = state.get_reg(r);
            if !value.is_cbgr_regref() || value.cbgr_regref_is_mut() != mutable {
                return None;
            }
            let slot = value.cbgr_regref_abs();
            let rel = Reg(u16::try_from(slot.checked_sub(frame.reg_base)?).ok()?);
            let generation = value.cbgr_regref_generation();
            if rel.0 >= frame.reg_count
                || slots.contains(&rel)
                || !state.registers.is_live_slot(slot)
                || !checked_operand_generation(generation, state.registers.get_generation(slot))
            {
                return None;
            }
            let source = state.get_reg(rel);
            if !source.is_small_string()
                && (!source.is_regular_ptr()
                    || state
                        .heap
                        .get_object(
                            source
                                .as_ptr::<u8>()
                                .wrapping_add(super::OBJECT_HEADER_SIZE),
                        )?
                        .type_id()
                        != TypeId::TEXT)
            {
                return None;
            }
            Some(rel)
        };
        let left = place(receiver, true)?;
        let right = place(args.start, false)?;
        if left == right {
            return None;
        }
        for entry in active.entries.iter().rev().take_while(|e| e.depth == depth) {
            let (t, version) = entry.pending;
            if !t.methods.borrowed_pair
                || !t.methods.resumes.contains(&pc)
                || Self::checked(state, t) != Some(version)
                || slots.contains(&t.result)
                || t.result == left
                || t.result == right
                || state.get_reg(t.result).to_bits() != t.bits
            {
                return None;
            }
        }
        Some(())
    }

    /// A prepared, by-value numeric method can leave an outer ordinary
    /// projection pending, exactly as cached_numeric does. Never rely on
    /// matching arity alone. Every retained receipt must still designate
    /// its own live slot, distinct from the inner watch and result.
    pub(in crate::interpreter) fn permits_numeric_graph(
        &self,
        state: &InterpreterState,
        dst: Maybe<Reg>,
    ) -> bool {
        let depth = state.call_stack.depth();
        if self.awaiting_method || self.glue.is_some() || self.depth > depth {
            return false;
        }
        if self.depth != depth {
            return true;
        }
        let Some(inner) = state.transient.pending.as_ref() else {
            return false;
        };
        if state.transient.watched_result() != Some(inner.result) || self.entries.is_empty() {
            return false;
        }
        for entry in self.entries.iter().rev().take_while(|e| e.depth == depth) {
            let (t, version) = entry.pending;
            if !t.methods.deferred
                || t.methods.witnessed
                || t.methods.borrowed_pair
                || t.methods.after_try.is_some()
                || t.bits == inner.bits
                || t.result == inner.result
                || Some(t.result) == dst
                || Self::checked(state, t) != Some(version)
                || state.get_reg(t.result).to_bits() != t.bits
            {
                return false;
            }
        }
        true
    }

    // A numeric cache hit can bypass begin_method. The selected convention
    // is incompatible with a borrowed pair even at the same arity and PC.
    pub(in crate::interpreter) fn selected_numeric(&mut self, depth: usize) {
        if self.depth == depth {
            if self.has_pair() || self.has_witness() {
                self.unresolved_call(depth);
            } else {
                self.awaiting_method = false;
            }
        }
    }

    pub(in crate::interpreter) fn end_numeric(&mut self) {
        if self.awaiting_method && !self.has_pair() && !self.has_witness() {
            self.unresolved_call(self.depth);
        }
    }

    pub(in crate::interpreter) fn end_method(&mut self) {
        if self.awaiting_method {
            self.unresolved_call(self.depth);
        }
    }

    // Only successful TryEnd dispatches reach this point. A catch or
    // interruption revokes the receipts before any handler can run.
    #[inline]
    pub(in crate::interpreter) fn try_end(state: &mut InterpreterState) {
        let depth = state.transient.local_lists.deferred.depth;
        if depth != 0 && state.call_stack.depth() == depth {
            Self::complete_arms(state, depth);
        }
    }

    fn complete_arms(state: &mut InterpreterState, depth: usize) {
        let pc = state.pc();
        let active = &mut state.transient.local_lists.deferred;
        if active.awaiting_method {
            active.unresolved_call(depth);
            return;
        }
        // Preserve unrelated permissions, including suspended parents.
        // Iterate backwards so removal never changes an unvisited index.
        for i in (0..active.entries.len()).rev() {
            let active = &mut state.transient.local_lists.deferred;
            let entry = &active.entries[i];
            if entry.depth != depth {
                break;
            }
            let (ticket, slot) = entry.pending;
            let exact_arm = ticket.methods.after_try;
            if exact_arm.is_some_and(|end| u32::from(end.get()) != pc) {
                continue;
            }
            let checked = Self::checked(state, ticket) == Some(slot);
            let matches = checked && {
                let current = state.get_reg(ticket.result);
                if exact_arm.is_some() {
                    if ticket.methods.replaced_with_unit {
                        current.is_unit()
                    } else {
                        current.to_bits() == ticket.bits
                    }
                } else {
                    // The ordinary deferred proof excludes every observation
                    // until definite overwrite, including exception handlers.
                    // The replacement need not produce a ticket of its own
                    // (e.g. an iterator's empty result). Scope exit can witness
                    // overwrite before unrelated user cleanup revokes grants.
                    ticket.methods.skip_edge.is_none() && current.to_bits() != ticket.bits
                }
            };
            // The conditional arm consumes its permission here even on a
            // failed check. A still-live ordinary value awaits a later exit.
            if !matches && exact_arm.is_none() {
                continue;
            }
            let active = &mut state.transient.local_lists.deferred;
            active.entries.remove(i);
            active.depth = active.entries.last().map_or(0, |item| item.depth);
            if matches {
                super::release(state, ticket, Value::from_bits(ticket.bits));
            }
        }
    }

    pub(in crate::interpreter) fn finish(state: &mut InterpreterState, result: Value) {
        let depth = state.call_stack.depth();
        let active = &mut state.transient.local_lists.deferred;
        if active.depth != depth {
            return;
        }
        if active.awaiting_method {
            active.unresolved_call(depth);
        }
        while state.transient.local_lists.deferred.depth == depth && depth != 0 {
            let active = &mut state.transient.local_lists.deferred;
            let Some(entry) = active.entries.pop() else {
                active.depth = 0;
                break;
            };
            active.depth = active.entries.last().map_or(0, |item| item.depth);
            Self::retire(state, entry.pending, result);
        }
    }

    fn retire(state: &mut InterpreterState, (t, slot): Receipt, result: Value) {
        if result.to_bits() != t.bits && Self::checked(state, t) == Some(slot) {
            super::release(state, t, Value::from_bits(t.bits));
        }
    }
}

impl Deferred {
    // A plain, still-live enclosing projection is valid both in its own
    // frame and while an ordinary child is materializing the next result.
    fn live_projection(
        state: &InterpreterState,
        frame: &crate::interpreter::stack::CallFrame,
        (t, version): Receipt,
    ) -> bool {
        t.methods.deferred
            && !t.methods.witnessed
            && !t.methods.borrowed_pair
            && t.methods.after_try.is_none()
            && Self::checked_at(state, t, frame) == Some(version)
            && super::live_receipt(state, t, state.registers.get(frame.reg_base, t.result)).is_some()
    }

    // Only a private, all-or-nothing New preview can park the caller's
    // receipts. It never begins or resolves a method on their behalf.
    // The caller supplies every input, output and retirement, including
    // unvisited blocks. Neither a slot nor an alias may enter that set.
    pub(in crate::interpreter) fn permits_closed_owner(
        &self,
        state: &InterpreterState,
        touched: u64,
    ) -> bool {
        let depth = state.call_stack.depth();
        if self.depth != depth {
            return self.depth < depth;
        }
        let Some(frame) = state.call_stack.current() else {
            return false;
        };
        if self.awaiting_method
            || self.glue.is_some()
            || !state.config.cbgr_enabled
            || !state.registers.direct_access()
            || frame.reg_count > 64
            || self.entries.last().is_none_or(|e| e.depth != depth)
        {
            return false;
        }
        for entry in self.entries.iter().rev().take_while(|e| e.depth == depth) {
            let t = entry.pending.0;
            if t.arity != 1
                || t.methods.skip_edge.is_some()
                || t.absent_handler.is_some()
                || t.result.0 >= frame.reg_count
                || touched & (1 << t.result.0) != 0
                || !Self::live_projection(state, frame, entry.pending)
            {
                return false;
            }
            let slot = frame.reg_base + u32::from(t.result.0);
            let mut inputs = touched;
            while inputs != 0 {
                let r = inputs.trailing_zeros() as u16;
                inputs &= inputs - 1;
                if r >= frame.reg_count {
                    return false;
                }
                let v = state.get_reg(Reg(r));
                if v.to_bits() == t.bits || v.is_cbgr_regref() && v.cbgr_regref_abs() == slot {
                    return false;
                }
            }
        }
        true
    }

    // The unissued inner result has no address. Validate every live
    // enclosing owner against the parent and the full pending write set.
    pub(in crate::interpreter) fn permits_preview(
        &self,
        state: &InterpreterState,
        touched: u32,
    ) -> bool {
        let Some(parent) = state.call_stack.parent() else {
            return false;
        };
        let depth = state.call_stack.depth() - 1;
        if self.awaiting_method || self.glue.is_some() || self.depth > depth {
            return false;
        }
        if self.depth != depth {
            return true;
        }
        let mut seen = false;
        for entry in self.entries.iter().rev().take_while(|e| e.depth == depth) {
            seen = true;
            let result = entry.pending.0.result;
            if result.0 >= 32
                || touched & (1 << result.0) != 0
                || !Self::live_projection(state, parent, entry.pending)
            {
                return false;
            }
        }
        seen
    }
}
