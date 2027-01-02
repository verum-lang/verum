//! Proof-carrying ownership for arrays of a returned or frame-local record.
//! Store allocation identities, never pointers to a stack frame. A missed
//! check retains storage and cannot change ordinary typed destruction.
use super::super::super::DirectRecord;
use super::{
    Allocation, ArrayAccess, FunctionId, InterpreterState, List, Locals, Maybe, OBJECT_HEADER_SIZE,
    Object, Reg, Value, check_direct_header, direct_record_traced, eligible, slot_generation,
    transfer::MAX_FIELDS,
};
use crate::{TypeId, interpreter::transient::RecordPlan};

const MAX_SITES: usize = 32;
const MAX_LIVE: usize = 8;

#[derive(Clone, Copy, PartialEq)]
enum Producer {
    Return(FunctionId),
    Entry { fields: u8 },
}

#[derive(Clone, Copy, PartialEq)]
struct Site {
    caller: FunctionId,
    producer: Producer,
    resume: u32,
    output: Reg,
    kind: TypeId,
}

pub(super) struct Field {
    owner: Allocation,
    backing: Allocation,
    capacity: usize,
    length: usize,
}

impl Field {
    pub(super) fn reissued(pair: super::transfer::ScannedField) -> Self {
        let (owner, backing, length) = pair.into_parts();
        Self::issued(&owner, &backing, length)
    }

    fn issued(owner: &Object, backing: &Object, length: usize) -> Self {
        Self {
            owner: Allocation::issued(owner),
            backing: Allocation::issued(backing),
            capacity: backing.header().size as usize / size_of::<Value>(),
            length,
        }
    }
}

struct Ticket {
    index: usize,
    record: Allocation,
    depth: usize,
    base: u32,
    binding: Reg,
    generation: (u32, u16),
    fields: [Maybe<Field>; MAX_FIELDS],
}

#[derive(Default)]
pub(super) struct Records {
    // Bounded, append-only within one verified image. An active index can
    // never be rebound to another consumer or another function.
    plans: List<(Site, Maybe<RecordPlan>)>,
    active: List<Ticket>,
    awaiting: Maybe<usize>,
}

impl Records {
    pub(super) fn interrupt(&mut self) {
        self.active.clear();
        self.awaiting = None;
    }

    pub(super) fn departing(&self, depth: usize) -> bool {
        self.active.last().is_some_and(|t| t.depth >= depth)
    }

    pub(super) fn depart(&mut self, depth: usize) {
        if self.departing(depth) {
            self.active.retain(|t| t.depth < depth);
        }
    }

    // A name-based intercept can read implicit operands. Require the
    // actual numeric selection, including within forwarded readers.
    pub(super) fn begin(&mut self, depth: usize, plain: bool) {
        if !self.active.is_empty() && (!plain || self.awaiting.replace(depth).is_some()) {
            self.interrupt();
        }
    }

    pub(super) fn selected(&mut self, depth: usize) {
        if self.awaiting == Some(depth) {
            self.awaiting = None;
        }
    }

    pub(super) fn end(&mut self) {
        if self.awaiting.is_some() {
            self.interrupt();
        }
    }
}

impl Locals {
    /// Hand off a private record (and its freshly cloned fixed-array fields)
    /// constructed and returned by a whole-function native JIT execution to the
    /// caller frame's `Records` tracker via [`Self::transferred`].
    pub(crate) fn handoff_native_returned_record(
        state: &mut InterpreterState,
        record: &Object,
        field_objects: &[Option<(Object, Object, usize)>],
    ) -> Maybe<()> {
        if field_objects.len() > MAX_FIELDS {
            return None;
        }
        let mut fields: [Maybe<Field>; MAX_FIELDS] = [const { None }; MAX_FIELDS];
        for (slot, entry) in fields.iter_mut().zip(field_objects.iter()) {
            if let Some((owner, backing, len)) = entry {
                *slot = Some(Field::issued(owner, backing, *len));
            }
        }
        Self::transferred(state, record, fields)
    }

    pub(super) fn transferred(
        state: &mut InterpreterState,
        record: &Object,
        fields: [Maybe<Field>; MAX_FIELDS],
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let parent = state.call_stack.parent()?;
        let depth = state.call_stack.depth().checked_sub(1)?;
        let site = Site {
            caller: parent.function,
            producer: Producer::Return(frame.function),
            resume: frame.return_pc,
            output: frame.return_reg,
            kind: record.type_id(),
        };
        if !eligible(state, site.caller)
            || !frame.parameter_convention_checked
            || !parent.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || parent.operand_end != u32::MAX
            || frame.caller_base != parent.reg_base
            || parent.pc != site.resume
            || parent.reg_count != state.module.get_function(site.caller)?.register_count
            || parent.reg_base.checked_add(u32::from(parent.reg_count))? != frame.reg_base
            || site.output.0 >= parent.reg_count
        {
            return None;
        }
        Self::issue_record(state, site, depth, parent.reg_base, record, fields)
    }

    // Local construction starts with the record, before its arrays exist.
    // Authorize the complete producer and all consumers before opening the
    // first field. An ordinary callee may have aliases in its caller.
    pub(in crate::interpreter) fn begin_record(
        state: &mut InterpreterState,
        output: Reg,
        record: &Object,
        count: usize,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        if state.call_stack.depth() != 1
            || !(1..=MAX_FIELDS).contains(&count)
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || output.0 >= frame.reg_count
            || !eligible(state, frame.function)
            || frame.reg_count != state.module.get_function(frame.function)?.register_count
            || !record.header().flags.is_empty()
            || state.transient.local_lists.records.departing(1)
        {
            return None;
        }
        let site = Site {
            caller: frame.function,
            producer: Producer::Entry {
                fields: count as u8,
            },
            resume: state.pc(),
            output,
            kind: record.type_id(),
        };
        Self::issue_record(
            state,
            site,
            1,
            frame.reg_base,
            record,
            [const { None }; MAX_FIELDS],
        )
    }

    fn issue_record(
        state: &mut InterpreterState,
        site: Site,
        depth: usize,
        base: u32,
        record: &Object,
        fields: [Maybe<Field>; MAX_FIELDS],
    ) -> Maybe<()> {
        let records = &mut state.transient.local_lists.records;
        if records.active.len() >= MAX_LIVE || records.awaiting.is_some() {
            return None;
        }
        let index = match records.plans.iter().position(|(key, _)| *key == site) {
            Some(i) => i,
            None if records.plans.len() < MAX_SITES => {
                let i = records.plans.len();
                let plan = match site.producer {
                    Producer::Return(id) => RecordPlan::prove(
                        &state.module,
                        id,
                        site.caller,
                        site.resume,
                        site.output,
                        site.kind,
                    ),
                    Producer::Entry { fields } => RecordPlan::prove_local(
                        &state.module,
                        site.caller,
                        site.resume,
                        site.output,
                        site.kind,
                        usize::from(fields),
                    ),
                };
                records.plans.push((site, plan));
                i
            }
            _ => return None,
        };
        let plan = state.transient.local_lists.records.plans[index]
            .1
            .as_ref()?;
        if !plan.private(&state.call_stack) {
            return None;
        }
        // A verdict warmed by a later visit cannot justify an earlier
        // intercept. Establish the ordinary argument ABI before publication.
        if !plan.permitted(state, site.caller) {
            return None;
        }
        let binding = plan.binding;
        let generation = slot_generation(state, base, binding)?;
        let active = &mut state.transient.local_lists.records.active;
        // Re-entry at the same store can abandon an older aggregate but
        // cannot transfer its ownership proof to the new one.
        active.retain(|t| t.depth != depth || t.binding != binding);
        active.push(Ticket {
            index,
            depth,
            base,
            binding,
            generation,
            fields,
            record: Allocation::issued(record),
        });
        Some(())
    }

    #[inline]
    pub(in crate::interpreter) fn has_record(&self) -> bool {
        !self.records.active.is_empty()
    }

    // Called only after an ordinary in-bounds store. A skipped store leaves
    // a hole and disqualifies the entire ticket, including its other fields.
    pub(in crate::interpreter) fn record_field(
        state: &mut InterpreterState,
        obj: Reg,
        field: usize,
        value: Value,
    ) -> Maybe<()> {
        let records = &state.transient.local_lists.records;
        let t = records.active.first()?;
        let site = records.plans[t.index].0;
        let Producer::Entry { fields } = site.producer else {
            return None;
        };
        let parent = state.get_reg(obj);
        if state.call_stack.depth() != 1
            || t.depth != 1
            || site.output != obj
            || !parent.is_regular_ptr()
            || t.record.address != parent.as_ptr::<u8>().addr()
            || field >= usize::from(fields)
            || t.fields[field].is_some()
            || !value.is_regular_ptr()
        {
            return None;
        }
        let decl = state.module.get_type(site.kind)?.fields.get(field)?;
        let Some(crate::types::TypeRef::Array { length, .. }) = &decl.declaration_type else {
            return None;
        };
        let len = usize::try_from(*length).ok()?;
        let owner = state
            .heap
            .get_object(value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))?;
        if owner.type_id() != TypeId::LIST || owner.header().size as usize != 3 * size_of::<Value>()
        {
            return None;
        }
        let addr = Value::from_bits(u64::from_ne_bytes(
            owner.data_slice()[16..24].try_into().ok()?,
        ));
        if !addr.is_regular_ptr() {
            return None;
        }
        let backing = state
            .heap
            .get_object(addr.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))?;
        if backing.type_id() != TypeId::UNIT
            || owner.epoch() != t.record.epoch
            || backing.epoch() != t.record.epoch
            || t.fields.iter().flatten().any(|f| {
                f.owner.address == owner.as_ptr().addr()
                    || f.backing.address == backing.as_ptr().addr()
            })
        {
            return None;
        }
        let pair = Field::issued(&owner, &backing, len);
        super::live_array(
            state,
            (&pair.owner, &pair.backing),
            pair.capacity,
            len,
            value,
            parent,
            ArrayAccess::Direct,
        )?;
        state.transient.local_lists.records.active[0].fields[field] = Some(pair);
        Some(())
    }

    pub(in crate::interpreter) fn retiring_record(
        state: &mut InterpreterState,
        src: Reg,
        value: Value,
    ) -> Maybe<Retired> {
        let records = &mut state.transient.local_lists.records;
        if records.active.is_empty() || records.awaiting.is_some() {
            return None;
        }
        let depth = state.call_stack.depth();
        let index = records
            .active
            .iter()
            .position(|t| t.depth == depth && t.binding == src)?;
        let ticket = records.active.remove(index);
        let (site, plan) = &state.transient.local_lists.records.plans[ticket.index];
        let plan = plan.as_ref()?;
        let frame = state.call_stack.current()?;
        if !value.is_regular_ptr()
            || frame.reg_base != ticket.base
            || frame.function != site.caller
            || !eligible(state, site.caller)
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || ticket.generation != slot_generation(state, ticket.base, src)?
            || ticket.record.epoch != state.heap.current_epoch()
            || state.heap.has_projections(ticket.record.address)
            || !plan.handler_absent(state)
            || !plan.permitted(state, site.caller)
        {
            return None;
        }
        let count = ticket.fields.iter().flatten().count();
        if let Producer::Entry { fields } = site.producer
            && count != usize::from(fields)
        {
            return None;
        }
        let record = ticket.record.live(
            state,
            value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            count,
        )?;
        if direct_record_traced() {
            return None;
        }
        check_direct_header(state, record.header())?;
        // The regular pointer above was resolved once by Allocation::live.
        // Keep the read view local to this immutable borrow of the VM.
        let object = DirectRecord {
            header: record.header(),
            data: record.data_ptr().cast(),
        };
        let mut retired = Retired([const { None }; MAX_FIELDS]);
        for (i, field) in ticket.fields.iter().flatten().enumerate() {
            let child = object.field(i)?;
            let pair = super::checked_array_storage(
                state,
                (&field.owner, &field.backing),
                field.capacity,
                field.length,
                child,
                value,
                ArrayAccess::Direct,
            )?;
            // Each field came from a fully scanned, exclusive pair. Only a
            // closed graph of positional readers can preserve that fact.
            // All allocation, projection and CBGR checks above still apply.
            if matches!(site.producer, Producer::Entry { .. }) || !plan.fields_unchanged() {
                super::scalar_prefix(&pair.1, field.length)?;
            }
            retired.0[i] = Some(pair);
        }
        Some(retired)
    }
}

pub(in crate::interpreter) struct Retired([Maybe<(Object, Object)>; MAX_FIELDS]);

impl Retired {
    pub(in crate::interpreter) fn release(self, state: &mut InterpreterState) {
        for (owner, backing) in self.0.into_iter().rev().flatten() {
            // SAFETY: exclusive, disjoint identities issued at construction
            // and just revalidated. Only callback-free owner retirement ran
            // since the final validation. No reader exposes either address.
            unsafe {
                state.heap.free(backing);
                state.heap.free(owner);
            }
        }
    }
}

#[cfg(test)]
#[path = "../../../../../../../tests/unit/record_array_access.rs"]
mod record_array_access;
