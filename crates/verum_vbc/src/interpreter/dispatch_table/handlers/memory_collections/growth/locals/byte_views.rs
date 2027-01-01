//! A ticket owns one fresh descriptor, including its optional inline bytes.
//! It never owns the source Text, borrowed or sliced storage.
//! Only an entirely private scalar tail may skip issuance. Every side exit
//! re-enters the ordinary VM before the first descriptor.

use super::super::super::direct_record;
use super::{
    Allocation, FunctionId, InterpreterState, List, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg,
    Value, eligible, slot_generation,
};
use crate::interpreter::registers::after_typed_drop;
use crate::{
    TypeId,
    interpreter::{heap, transient::ViewPlan},
};

mod execute;

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/optional_view.rs"]
mod optional_view;

const MAX_PLANS: usize = 64;

struct Issue {
    pc: u16,
    descriptor: Allocation,
    bytes: usize,
    ptr: usize,
    len: u64,
}

#[derive(Default)]
pub(super) struct Views {
    plans: List<(FunctionId, Maybe<ViewPlan>)>,
    exposed_depth: usize,
    // One independent producer can run inside a proven disjoint call.
    // Keep the two ledgers separate, including their allocation identities.
    current: Window,
    parked: Window,
    awaiting_method: usize,
}

impl Views {
    #[inline]
    pub(super) fn has_active(&self) -> bool {
        self.current.active.is_some() || self.parked.active.is_some()
    }
}

#[derive(Default)]
pub(super) struct Window {
    active: Maybe<(usize, u32, usize)>,
    generations: List<(u32, u16)>,
    issued: List<Issue>,
    method_window: u16,
    cleanup: Maybe<(u16, Reg)>,
}

impl Locals {
    // Only the matched list grant can return a byte loan. The nested
    // destructor cannot use it. A second boundary, a throw or a failed
    // detachment consumes the grant without restoring the loan.
    pub(super) fn resume_views(
        state: &mut InterpreterState,
        depth: usize,
        base: u32,
        caller: FunctionId,
        mut loan: Window,
    ) {
        let Some((end, src)) = loan.cleanup.take() else {
            return;
        };
        let Some((root, origin, index)) = loan.active else {
            return;
        };
        let views = &state.transient.local_lists.views;
        if (root, origin) == (depth, base)
            && depth == state.call_stack.depth()
            && checked_frame(state, caller)
            && state.reg_base() == base
            && state.pc() == u32::from(end)
            && state.get_reg(src).is_unit()
            && views.current.active.is_none()
            && views.parked.active.is_none()
            && views.awaiting_method == 0
            && let Some((id, Some(plan))) = views.plans.get(index)
            && *id == caller
            && plan.accepts_cleanup(caller, state.pc(), src)
        {
            state.transient.local_lists.views.current = loan;
        }
    }

    pub(in crate::interpreter) fn selected_reader(
        &mut self,
        depth: usize,
        edge: Maybe<(u32, FunctionId, crate::instruction::RegRange, Reg)>,
    ) {
        let views = &mut self.views;
        if views.check_reader(depth)
            && !edge.is_some_and(|(pc, target, args, dst)| {
                views
                    .contract()
                    .is_some_and(|(_, p)| p.accepts_reader(pc, target, args, dst))
            })
        {
            views.interrupt();
        }
    }

    // Only the actual successful append discharges this obligation. A
    // declared method named like an append cannot substitute for it.
    #[inline]
    pub(super) fn appended_view(state: &mut InterpreterState, owner: Value, element: Value) {
        let views = &state.transient.local_lists.views;
        if views.awaiting_method == 0 || !views.expects_append(state.call_stack.depth()) {
            return;
        }
        let matched = state.call_stack.current().is_some_and(|f| {
            views.awaiting_method == state.call_stack.depth()
                && element.is_int()
                && owner.is_regular_ptr()
                && views
                    .contract()
                    .and_then(|(_, p)| p.append_slots(f.function, f.pc))
                    .is_some_and(|(list, item)| {
                        state.get_reg(list).to_bits() == owner.to_bits()
                            && state.get_reg(item).to_bits() == element.to_bits()
                    })
        });
        let views = &mut state.transient.local_lists.views;
        if matched {
            views.awaiting_method = 0;
        } else {
            views.interrupt();
        }
    }

    // Only an actual declared frame with disjoint operands can discharge
    // a mutable method edge. Other loans never gain this permission.
    #[inline]
    pub(in crate::interpreter) fn selected_disjoint_mutable(&mut self, depth: usize) {
        let views = &mut self.views;
        if views.awaiting_method == depth
            && let Some((root, _, index)) = views.current.active
            && root == depth
            && views.plans[index].1.as_ref().is_some_and(|p| p.length_only)
        {
            views.selected(depth);
        }
    }

    /// A host can inspect or replace live registers at any suspension,
    /// including *before* the first AsBytes. The facts inferred from an
    /// earlier instruction (e.g. an integer index) no longer certify such
    /// a frame. Only grant ownership to a fresh entry or a later callee.
    /// Nested dispatch disables transient ownership and leaves this floor
    /// intact. On revisiting an exposed depth we conservatively decline.
    pub(in crate::interpreter) fn begin_dispatch(state: &mut InterpreterState) {
        let fresh = state
            .call_stack
            .current()
            .is_some_and(|frame| frame.pc == 0 && !frame.parameter_convention_checked);
        if fresh {
            state.registers.prepare_entry();
        }
        state.transient.local_lists.closed = Self::closed_entry(state);
        state.transient.local_lists.views.exposed_depth =
            state.call_stack.depth().saturating_sub(usize::from(fresh));
    }

    // Called only when the actual receiver and argument range are about
    // to be transferred to a normal frame. An intercept, direct leaf or
    // delayed Deref cannot discharge a method loan.
    #[inline]
    pub(in crate::interpreter) fn selected_view_argument(
        state: &mut InterpreterState,
        target: FunctionId,
        receiver: Reg,
        args: crate::instruction::RegRange,
        dst: Reg,
    ) {
        let views = &state.transient.local_lists.views;
        if views.awaiting_method == 0 || args.count != 1 {
            return;
        }
        let Some((depth, _, index)) = views.current.active else {
            return;
        };
        if depth != views.awaiting_method
            || depth != state.call_stack.depth()
            || !eligible(state, target)
            || !state.registers.direct_access()
        {
            return;
        }
        let [issue] = views.current.issued.as_slice() else {
            return;
        };
        let value = state.get_reg(args.start);
        if !value.is_regular_ptr() || value.as_ptr::<u8>().addr() != issue.descriptor.address {
            return;
        }
        let pc = state.pc();
        let views = &mut state.transient.local_lists.views;
        if let Some(window) = views.plans[index]
            .1
            .as_mut()
            .and_then(|plan| plan.method_window(&state.module, target, pc, receiver, args, dst))
        {
            views.current.method_window = window;
            views.awaiting_method = 0;
        }
    }

    pub(in crate::interpreter) fn track_view(
        state: &mut InterpreterState,
        dst: Reg,
        descriptor: &Object,
    ) {
        // A negative verdict is as stable as a positive one for the life
        // of this admitted image. Do not move the ownership ledger or
        // rebuild the CFG for a view passed to an opaque consumer.
        let Some(index) = state
            .call_stack
            .current()
            .is_some_and(|frame| frame.pc == frame.operand_end)
            .then(|| Views::plan(state))
            .flatten()
        else {
            if state.transient.local_lists.views.current.active.is_some() {
                state.transient.local_lists.views.interrupt();
            }
            return;
        };
        let mut views = std::mem::take(&mut state.transient.local_lists.views);
        if views.issue(state, index, dst, descriptor).is_none() {
            views.interrupt();
        }
        state.transient.local_lists.views = views;
    }
}

impl Window {
    // A single static Mov may run zero or more times. An untouched
    // destination stays Unit, including when this path skipped the issue.
    // Every non-empty copy must still name that exact allocation. This
    // alias cannot stand in for the primary receipt in the seen mask.
    fn accepts_optional(
        &self,
        site: u16,
        value: Value,
        initial: (u32, u16),
        current: (u32, u16),
    ) -> bool {
        initial == current
            && (value.is_unit()
                || value.is_regular_ptr()
                    && self.issued.iter().any(|issue| {
                        issue.pc == site
                            && value.as_ptr::<u8>().addr() == issue.descriptor.address
                    }))
    }

    fn clear(&mut self) {
        self.active = None;
        self.generations.clear();
        self.issued.clear();
        self.method_window = 0;
        self.cleanup = None;
    }
}

impl Views {
    pub(super) fn issued_table(
        &self,
        depth: usize,
        caller: FunctionId,
        publish: u32,
        dst: Reg,
    ) -> Maybe<u64> {
        let (root, _, index) = self.current.active?;
        let (id, Some(plan)) = self.plans.get(index)? else {
            return None;
        };
        if root != depth
            || caller != *id
            || self.awaiting_method != 0
            || self.parked.active.is_some()
        {
            return None;
        }
        plan.issued_table(publish, dst)
    }

    pub(super) fn take_cleanup(
        &mut self,
        depth: usize,
        base: u32,
        caller: FunctionId,
        pc: u32,
        src: Reg,
    ) -> Maybe<Window> {
        let (root, origin, index) = self.current.active?;
        let (id, Some(plan)) = self.plans.get(index)? else {
            return None;
        };
        if (root, origin) != (depth, base)
            || *id != caller
            || self.awaiting_method != 0
            || self.parked.active.is_some()
            || !plan.accepts_cleanup(caller, pc, src)
        {
            return None;
        }
        self.current.cleanup = Some((u16::try_from(pc).ok()?, src));
        Some(std::mem::take(&mut self.current))
    }

    fn contract(&self) -> Maybe<(usize, &ViewPlan)> {
        let (root, _, index) = self.current.active?;
        let plan = self.plans.get(index)?.1.as_ref()?;
        plan.closes_readers().then_some((root, plan))
    }

    #[inline]
    pub(super) fn check_reader(&self, depth: usize) -> bool {
        self.contract()
            .is_some_and(|(root, p)| depth == root && p.reader_depth != 0)
    }

    fn expects_append(&self, depth: usize) -> bool {
        self.contract()
            .is_some_and(|(root, p)| depth == root + 1 && p.reader_depth != 0)
    }

    pub(super) fn interrupt(&mut self) {
        self.current.clear();
        self.parked.clear();
        self.awaiting_method = 0;
    }

    #[inline]
    fn observes(&self, depth: usize) -> bool {
        let Some((root, _, index)) = self.current.active else {
            return false;
        };
        self.plans[index]
            .1
            .as_ref()
            // A direct reader can lend a view to Call. A length-only frame
            // may have opaque arguments and mutable unrelated receivers:
            // reject implicit operands even if the explicit range is disjoint.
            .is_some_and(|plan| {
                plan.reader_depth != 0
                    && depth >= root
                    && depth - root <= usize::from(plan.reader_depth)
                    || depth == root && (plan.lends_method() || plan.length_only)
            })
    }

    pub(super) fn unresolved_call(&mut self, depth: usize) {
        // A scalar-sum loan checks the actual destination frame on both
        // cold and cached calls. All other readers still require a hit.
        if self.observes(depth) && !self.check_reader(depth) {
            self.interrupt()
        }
    }

    pub(super) fn begin_method(&mut self, depth: usize, plain: bool) {
        if self.observes(depth) {
            if (plain || self.expects_append(depth)) && self.awaiting_method == 0 {
                self.awaiting_method = depth
            } else {
                self.interrupt()
            }
        }
    }

    pub(super) fn selected(&mut self, depth: usize) {
        if self.awaiting_method == depth && !self.expects_append(depth) {
            self.awaiting_method = 0;
        }
    }

    pub(super) fn end_method(&mut self) {
        if self.awaiting_method != 0 {
            self.interrupt()
        }
    }

    pub(super) fn departing(&self, depth: usize) -> bool {
        self.current.active.is_some_and(|(d, _, _)| d == depth)
    }

    fn plan(state: &mut InterpreterState) -> Maybe<usize> {
        let frame = state.call_stack.current()?;
        if state.call_stack.depth() <= state.transient.local_lists.views.exposed_depth
            || !checked_frame(state, frame.function)
        {
            return None;
        }
        let plans = &mut state.transient.local_lists.views.plans;
        let index = match plans.iter().position(|(id, _)| *id == frame.function) {
            Some(index) => index,
            None if plans.len() < MAX_PLANS => {
                let index = plans.len();
                plans.push((
                    frame.function,
                    ViewPlan::prove(&state.module, frame.function),
                ));
                index
            }
            _ => return None,
        };
        plans[index].1.is_some().then_some(index)
    }

    fn issue(
        &mut self,
        state: &InterpreterState,
        index: usize,
        dst: Reg,
        descriptor: &Object,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let plan = self.plans[index].1.as_ref()?;
        let depth = state.call_stack.depth();
        let key = (depth, frame.reg_base, index);
        if let Some((root, _, _)) = self.current.active
            && root < depth
        {
            if root + 1 != depth || self.parked.active.is_some() || self.awaiting_method != 0 {
                return None;
            }
            std::mem::swap(&mut self.current, &mut self.parked);
        }
        if plan.builder && state.transient.local_lists.append.depth != depth
            || !plan.producer(frame.pc, dst)
            || self.current.issued.len() >= ViewPlan::MAX_ISSUES
            || self
                .current
                .issued
                .iter()
                .any(|issue| u32::from(issue.pc) == frame.pc)
            || self.current.active.is_some_and(|current| current != key)
        {
            return None;
        }
        if let Some(source) = plan.arguments {
            let f = state.module.get_function(frame.function)?;
            for i in 0..f.params.len() {
                let reg = Reg(i as u16);
                if reg != source && !state.get_reg(reg).is_int() {
                    return None;
                }
            }
        }
        if self.current.active.is_none() {
            // No address of a local slot can be made in this body. Even
            // stale incoming references to physical frame slots disqualify
            // it. direct_access guarantees unmapped register indices.
            if !private_frame(state, frame.reg_base) {
                return None;
            }
            for &reg in &plan.slots {
                if frame.receiver_may_be_borrowed(reg) {
                    return None;
                }
                self.current
                    .generations
                    .push(slot_generation(state, frame.reg_base, reg)?);
            }
            self.current.active = Some(key);
        }
        // SAFETY: fresh BYTE_SLICE descriptor with both words initialized.
        let (ptr, len) = unsafe { heap::byte_slice_payload(descriptor.as_ptr().cast()) };
        self.current.issued.push(Issue {
            pc: u16::try_from(frame.pc).ok()?,
            descriptor: Allocation::issued(descriptor),
            bytes: descriptor.size() as usize,
            ptr: ptr.addr(),
            len,
        });
        Some(())
    }

    pub(super) fn forwarding(&self, depth:usize, caller:FunctionId)->Maybe<Maybe<u16>> {
        let (d,_,i)=self.current.active?;
        let (id,Some(plan))=self.plans.get(i)? else{return None};
        (d==depth && *id==caller && plan.confined_receiver).then_some(plan.forwarded_receiver)
    }

    pub(super) fn finish(state: &mut InterpreterState, result: Value) -> bool {
        let mut views = std::mem::take(&mut state.transient.local_lists.views);
        let mut released = false;
        if views.awaiting_method != 0 || views.release(state, result).is_none() {
            views.interrupt();
        } else {
            released = views.current.active.is_some_and(|(d,_,i)| {
                views.plans[i].1.as_ref().is_some_and(|plan|plan.confined_receiver &&
                    (d==2 && plan.builder || d==3 && plan.arguments==Some(Reg(0))))
            });
            views.current.clear();
            if views.parked.active.is_some() {
                std::mem::swap(&mut views.current, &mut views.parked);
            }
        }
        state.transient.local_lists.views = views;
        released
    }

    fn release(&self, state: &mut InterpreterState, result: Value) -> Maybe<()> {
        let (depth, base, index) = self.current.active?;
        let (function, Some(plan)) = self.plans.get(index)? else {
            return None;
        };
        let frame = state.call_stack.current()?;
        if depth != state.call_stack.depth()
            || frame.reg_base != base
            || frame.operand_end != u32::MAX
            || !checked_frame(state, *function)
            || plan.lends_method() && self.current.method_window == 0
            || if plan.returns_integer() {
                !result.is_int()
            } else if plan.closes_readers() {
                !scalar_sum(state, plan, result)
            } else {
                !(plan.builder
                    || result.is_bool()
                    || result.is_int()
                    || result.is_unit()
                    || plan.arguments.is_some()
                        && (result.is_small_string()
                            || result.is_regular_ptr()
                                && state
                                    .heap
                                    .get_object(
                                        result.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
                                    )
                                    .is_some_and(|obj| obj.type_id() == TypeId::TEXT)))
            }
        {
            return None;
        }
        let exit = plan.exit(frame.pc)?;
        if plan.slots.len() != self.current.generations.len() {
            return None;
        }
        if plan.builder {
            state
                .transient
                .local_lists
                .append
                .returning(state, result)?;
        }
        // Verify every live copy and every dropped binding before modifying
        // anything. The ordinary DropTyped has bumped the latter exactly once.
        let mut seen = 0u32;
        for (&reg, &(generation, epoch)) in plan.slots.iter().zip(&self.current.generations) {
            let Some((site, dropped)) = exit.primary(reg) else {
                if let Some(site) = exit.optional(reg) {
                    if frame.receiver_may_be_borrowed(reg)
                        || !self.current.accepts_optional(
                            site,
                            state.get_reg(reg),
                            (generation, epoch),
                            slot_generation(state, base, reg)?,
                        )
                    {
                        return None;
                    }
                } else if exit.cleared(reg)
                    && (frame.receiver_may_be_borrowed(reg)
                        || slot_generation(state, base, reg)? != (generation, epoch)
                        || !state.get_reg(reg).is_unit())
                {
                    return None;
                }
                continue;
            };
            let pos = self
                .current
                .issued
                .iter()
                .position(|issue| issue.pc == site)?;
            seen |= 1 << pos;
            let value = state.get_reg(reg);
            if frame.receiver_may_be_borrowed(reg)
                || slot_generation(state, base, reg)?
                    != after_typed_drop((generation, epoch), dropped)?
                || if dropped {
                    !value.is_unit()
                } else {
                    !value.is_regular_ptr()
                        || value.as_ptr::<u8>().addr()
                            != self.current.issued[pos].descriptor.address
                }
            {
                return None;
            }
        }
        if seen.count_ones() as usize != self.current.issued.len() {
            return None;
        }
        let mut owners = [const { None }; ViewPlan::MAX_ISSUES];
        for (issue, dst) in self.current.issued.iter().zip(owners.iter_mut()) {
            *dst = Some(issue.validate(state)?);
        }
        // A returned child's slot generations are invalidated by pop,
        // but RegisterFile::get can read the backing words above top.
        // Only the closed readers could have received the descriptor,
        // and the sum of their register counts bounds every such slot.
        // Leave unrelated values and all generations untouched.
        let window = plan.reader_window.max(self.current.method_window);
        if window != 0 {
            let start = u32::try_from(state.registers.top()).ok()?;
            for loan in &self.current.issued {
                let ptr = Value::from_ptr(loan.descriptor.address as *mut u8);
                for i in 0..window {
                    if state.registers.get(start, Reg(i)).to_bits() == ptr.to_bits() {
                        state.registers.set(start, Reg(i), Value::unit());
                    }
                }
            }
        }
        for &reg in &plan.slots {
            if exit.needs_clear(reg) {
                state.set_reg(reg, Value::unit());
            }
        }
        for descriptor in owners.into_iter().flatten().rev() {
            // SAFETY: disjoint allocations issued by this frame, identities
            // checked above. All copies were confined and cleared. Nothing
            // can observe the storage between here and pop_frame.
            unsafe {
                state.heap.free(descriptor);
            }
        }
        Some(())
    }
}

fn scalar_sum(state: &InterpreterState, plan: &ViewPlan, result: Value) -> bool {
    if !result.is_regular_ptr() {
        return false;
    }
    let Some(object) = state
        .heap
        .get_object(result.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
    else {
        return false;
    };
    if !object.header().flags.contains(heap::ObjectFlags::VARIANT) {
        return false;
    }
    let data = object.data_slice();
    let Some((header, fields)) = data.split_first_chunk::<8>() else {
        return false;
    };
    let tag = u32::from_ne_bytes(header[..4].try_into().unwrap());
    let arity = u32::from_ne_bytes(header[4..].try_into().unwrap());
    plan.accepts_sum(object.type_id(), tag, arity)
        && fields.len() == arity as usize * 8
        && fields
            .chunks_exact(8)
            .all(|word| Value::from_bits(u64::from_ne_bytes(word.try_into().unwrap())).is_int())
}

fn private_frame(state: &InterpreterState, base: u32) -> bool {
    let top = state.registers.top();
    top <= 1024 && !(0..top as u32).any(|slot| {
        let v = state.registers.get_absolute(slot);
        v.is_cbgr_regref() && v.cbgr_regref_abs() >= base
    })
}

fn checked_frame(state: &InterpreterState, function: FunctionId) -> bool {
    state.call_stack.current().is_some_and(|f| {
        f.function == function
            && f.parameter_convention_checked
            && eligible(state, function)
            && state
                .module
                .get_function(function)
                .is_some_and(|body| f.reg_count == body.register_count)
            && f.reg_base
                .checked_add(u32::from(f.reg_count))
                .map(|n| n as usize)
                == Some(state.registers.top())
    })
}

impl Issue {
    fn validate(&self, state: &InterpreterState) -> Maybe<Object> {
        let base = self.descriptor.address;
        let data = (base as *mut u8).wrapping_add(OBJECT_HEADER_SIZE);
        let descriptor = self.descriptor.live_bytes(state, data, self.bytes)?;
        if descriptor.type_id() != TypeId::BYTE_SLICE
            || self.bytes < 16
            || state.heap.has_projections(base)
            || state.cbgr_mutable_ptrs.contains(&data.addr())
        {
            return None;
        }
        direct_record(state, Value::from_ptr(descriptor.as_ptr()))?;
        // SAFETY: the exact allocation still contains the original two words.
        let (ptr, len) = unsafe { heap::byte_slice_payload(descriptor.as_ptr().cast()) };
        if (ptr.addr(), len) != (self.ptr, self.len) {
            return None;
        }
        // An out-of-line view borrows external storage. Only an inline
        // payload belongs to this object and must end exactly at its end.
        if self.bytes > 16
            && (ptr != data.wrapping_add(16)
                || len != (self.bytes - 16) as u64
                || state.cbgr_mutable_ptrs.contains(&ptr.addr()))
        {
            return None;
        }
        Some(descriptor)
    }
}
