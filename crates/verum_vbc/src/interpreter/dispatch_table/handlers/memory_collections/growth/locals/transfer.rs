//! Consume frame-private numeric arrays in the terminal initialization of
//! a fresh record. The destination storage is still private at New. All
//! guards precede every field write and the first change to an allocation.
//! The cache holds only declaration and wire facts, never an object or slot.
use super::{
    ArrayAccess, FunctionId, InterpreterState, Locals, Maybe, Object, Reg, Value, eligible,
};
use crate::{
    bytecode::decode_instruction,
    copy_plan::{CopyNode, direct_node},
    drop_plan::{self, DropPlan},
    instruction::{ExtendedSubOpcode, Instruction as I, Opcode},
    interpreter::{
        dispatch_table::{handlers::cbgr, may_publish},
        heap::{OBJECT_HEADER_SIZE, ObjectFlags},
    },
    types::{TypeId, TypeKind, TypeRef},
};

pub(super) use crate::interpreter::transient::MAX_RECORD_FIELDS as MAX_FIELDS;
const MAX_DROPS: usize = 16;
const SITES: usize = 64;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Site {
    function: FunctionId,
    pc: u32,
    owner: Reg,
    kind: TypeId,
    count: u8,
}

#[derive(Clone, Copy)]
struct Field {
    source: Reg,
    length: u16,
}

#[derive(Clone, Copy)]
struct Plan {
    fields: [Field; MAX_FIELDS],
    output: Reg,
    drops: [(Reg, Maybe<u16>); MAX_DROPS],
    low_drops: u64,
    count: usize,
    resume: u32,
    // The final handler exit and return run under ordinary dispatch.
    remaining: u64,
    ends_try: bool,
}

#[derive(Default)]
pub(super) struct Cache {
    index: crate::interpreter::AddrTable<u64, u16>,
    entries: verum_common::List<(Site, Maybe<Plan>)>,
}

impl Cache {
    #[inline]
    fn key(site: &Site) -> u64 {
        (u64::from(site.function.0) << 32)
            ^ (u64::from(site.pc) << 16)
            ^ (u64::from(site.owner.0) << 8)
            ^ u64::from(site.kind.0)
            ^ u64::from(site.count)
    }

    #[inline]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    fn get(&self, site: &Site) -> Option<&Maybe<Plan>> {
        if let Some(&idx) = self.index.get(&Self::key(site)) {
            let entry = &self.entries[usize::from(idx)];
            if entry.0 == *site {
                return Some(&entry.1);
            }
        }
        self.entries.iter().find(|(s, _)| s == site).map(|(_, p)| p)
    }

    fn insert(&mut self, site: Site, plan: Maybe<Plan>) {
        if let Some(existing) = self.entries.iter_mut().find(|(s, _)| *s == site) {
            existing.1 = plan;
            return;
        }
        let idx = self.entries.len() as u16;
        self.entries.push((site, plan));
        self.index.insert(Self::key(&site), idx);
    }
}

impl Plan {
    #[inline]
    fn drops_root(&self, root: Reg) -> bool {
        if root.0 < 64 {
            self.low_drops & (1u64 << root.0) != 0
        } else {
            self.drops[..self.count].iter().any(|&(r, _)| r == root)
        }
    }

    fn lower(state: &InterpreterState, site: Site) -> Maybe<Self> {
        let ty = state.module.get_type(site.kind)?;
        let n = usize::from(site.count);
        if ty.kind != TypeKind::Record
            || ty.fields.len() != n
            || ty.drop_fn.is_some()
            || !ty.type_params.is_empty()
        {
            return None;
        }
        let code = state.current_bytecode()?;
        let mut pc = site.pc as usize;
        let mut fields = [Field {
            source: Reg(0),
            length: 0,
        }; MAX_FIELDS];
        let mut temp = None;
        for (index, decl) in ty.fields.iter().enumerate() {
            let I::CloneTyped { dst, src, type_ref } = decode_instruction(code, &mut pc).ok()?
            else {
                return None;
            };
            let TypeRef::Array { element, length } = &type_ref else {
                return None;
            };
            if !matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric())
                || !matches!(direct_node(element), Some(CopyNode::Identity))
                || decl.declaration_type.as_ref() != Some(&type_ref)
                || temp.is_some_and(|r| r != dst)
                || dst == site.owner
                || src == site.owner
                || dst == src
                || fields[..index].iter().any(|f| f.source == src)
            {
                return None;
            }
            let I::SetF {
                obj,
                field_idx,
                value,
            } = decode_instruction(code, &mut pc).ok()?
            else {
                return None;
            };
            if obj != site.owner || field_idx as usize != index || value != dst {
                return None;
            }
            fields[index] = Field {
                source: src,
                length: (*length).try_into().ok()?,
            };
            temp = Some(dst);
        }
        let I::Mov { dst: output, src } = decode_instruction(code, &mut pc).ok()? else {
            return None;
        };
        if src != site.owner || Some(output) != temp {
            return None;
        }

        // Only trivial cleanups may follow the field writes. Prove every
        // source dies, and retain the original order of slot invalidations.
        let mut drops = [(Reg(0), None); MAX_DROPS];
        let mut count = 0;
        let mut low_drops = 0u64;
        let mut consumed = 0usize;
        while code.get(pc..)?.starts_with(&[
            Opcode::Extended.to_byte(),
            ExtendedSubOpcode::DropTyped.to_byte(),
        ]) {
            let I::DropTyped { src, type_ref } = decode_instruction(code, &mut pc).ok()? else {
                return None;
            };
            if src == output || src == site.owner || drops[..count].iter().any(|&(r, _)| r == src) {
                return None;
            }
            if let Some(i) = fields[..n].iter().position(|f| f.source == src) {
                if ty.fields[i].declaration_type.as_ref() != Some(&type_ref) {
                    return None;
                }
                consumed += 1;
            }
            match &type_ref {
                TypeRef::Concrete(id)
                    if id.is_numeric() && drop_plan::has_trivial_cleanup(&type_ref) => {}
                TypeRef::Array { element, .. }
                    if matches!(element.as_ref(), TypeRef::Concrete(id) if id.is_numeric())
                        && matches!(
                            drop_plan::build(&state.module, &type_ref).ok()?,
                            DropPlan::Ignore
                        ) => {}
                _ => return None,
            }
            let length = match type_ref {
                TypeRef::Array { length, .. } => Some(length.try_into().ok()?),
                _ => None,
            };
            *drops.get_mut(count)? = (src, length);
            if src.0 < 64 {
                low_drops |= 1u64 << src.0;
            }
            count += 1;
        }
        if consumed != n {
            return None;
        }
        let resume = pc.try_into().ok()?;
        let mut remaining = 1;
        let mut end = decode_instruction(code, &mut pc).ok()?;
        let ends_try = matches!(end, I::TryEnd);
        if ends_try {
            remaining += 1;
            end = decode_instruction(code, &mut pc).ok()?;
        }
        if let I::Jmp { offset } = end {
            if offset < 0 {
                return None;
            }
            pc = pc.checked_add(offset as usize)?;
            if *code.get(pc)? != Opcode::Ret.to_byte() {
                return None;
            }
            remaining += 1;
            end = decode_instruction(code, &mut pc).ok()?;
        }
        matches!(end,I::Ret { value } if value == output).then_some(Self {
            fields,
            output,
            drops,
            low_drops,
            count,
            resume,
            remaining,
            ends_try,
        })
    }
}

// Issued only after the full Direct check. Header reissue changes no
// element. The length travels with the checked pair through publication.
pub(super) struct ScannedField {
    owner: Object,
    backing: Object,
    length: usize,
}

impl ScannedField {
    pub(super) fn into_parts(self) -> (Object, Object, usize) {
        (self.owner, self.backing, self.length)
    }
}

impl Locals {
    pub(in crate::interpreter) fn transfer_fields(
        state: &mut InterpreterState,
        dst: Reg,
        record: Object,
        count: usize,
    ) -> Maybe<()> {
        let locals = &state.transient.local_lists;
        let frame = state.call_stack.current()?;
        if !(1..=MAX_FIELDS).contains(&count)
            || count > locals.active.len()
            || locals.depth != state.call_stack.depth()
            || state.config.count_instructions
            || state.config.typed_copy_limits.max_work == 0
            || !eligible(state, frame.function)
            || !record.header().flags.is_empty()
            || super::super::super::direct_record(state, state.get_reg(dst)).is_none()
            || !state
                .current_bytecode()?
                .get(frame.pc as usize..)?
                .starts_with(&[
                    Opcode::Extended.to_byte(),
                    ExtendedSubOpcode::CloneTyped.to_byte(),
                ])
        {
            return None;
        }
        let site = Site {
            function: frame.function,
            pc: frame.pc,
            owner: dst,
            kind: record.type_id(),
            count: count as u8,
        };
        let cache = &locals.transfers;
        let plan = match cache.get(&site) {
            Some(plan) => (*plan)?,
            None if cache.len() < SITES => {
                let plan = Plan::lower(state, site);
                state.transient.local_lists.transfers.insert(site, plan);
                plan?
            }
            None => return None,
        };
        let depth = state.call_stack.depth();
        let active_handler = state
            .exception_handlers
            .peek()
            .filter(|h| h.stack_depth >= depth);
        if plan.ends_try != active_handler.is_some()
            || active_handler.is_some_and(|h| {
                h.stack_depth != depth
                    || h.func_id != site.function
                    || h.reg_base != state.reg_base() as usize
            })
        {
            return None;
        }
        let charged = (2 * count + 1 + plan.count) as u64;
        let end = state
            .global_instruction_count
            .checked_add(charged + plan.remaining)?;
        if state.config.max_instructions != 0 && end > state.config.max_instructions {
            return None;
        }
        // Eligibility was checked before the plan lookup. The only possible
        // change since then was inserting a wire plan into this site's cache.
        let frame = super::LocalFrame::inspect(state)?;
        let parent = state.get_reg(dst);
        let epoch = state.heap.current_epoch();
        let locals = &state.transient.local_lists;
        let mut pairs = [const { None }; MAX_FIELDS];
        let mut total = 0;
        let mut candidates = locals.active.as_slice();
        for (slot, field) in pairs.iter_mut().zip(&plan.fields[..count]) {
            // The plan has distinct sources. Only skip a matching prefix.
            // A miss can be the first binding for a later field.
            let (first, rest) = candidates.split_first()?;
            let local = if first.binding == field.source {
                candidates = rest;
                first
            } else {
                rest.iter().find(|l| l.binding == field.source)?
            };
            let producer = &local.producer;
            if producer.owner.epoch != epoch
                || producer.backing.epoch != epoch
                || local.dropped
                || local.len != usize::from(field.length)
                || producer.list == plan.output
                || producer.list == dst
                || plan.drops_root(producer.list)
                || state.get_reg(field.source).to_bits() != state.get_reg(producer.list).to_bits()
                || producer.owner.kind != TypeId::LIST
                || producer.backing.kind != TypeId::UNIT
            {
                return None;
            }
            let (owner, backing) = local.storage(&frame, parent, ArrayAccess::Direct)?;
            let pair = ScannedField {
                owner,
                backing,
                length: local.len,
            };
            let payload = (3 + producer.capacity) * size_of::<Value>();
            if payload > state.config.typed_copy_limits.max_allocation_bytes {
                return None;
            }
            total += payload + 2 * OBJECT_HEADER_SIZE;
            *slot = Some((pair, producer.list));
        }

        // The plan requires distinct sources, each matched to a local with
        // that binding. Equal cardinality proves a bijection in any order.
        let exclusive = count == locals.active.len() && !locals.has_active_cleanup_for(depth);

        // All source/backing identities come from distinct private NewList
        // grants. Reissue them in copy order, matching the ordinary backing
        // type. No borrow, captured address, or projected field can survive.
        // A numeric array must not survive solely because its constructor
        // straddled a poll with no pending observer. Keep the real wire
        // continuation whenever cancellation or a timeout can be observed.
        if !may_publish(state, state.global_instruction_count, end) {
            return None;
        }
        let mut next = state.heap.transfer_budget(2 * count as u32, total)?;
        let mut fields = [const { None }; MAX_FIELDS];
        for (index, (mut pair, root)) in pairs.into_iter().flatten().enumerate() {
            let value = state.get_reg(root);
            // SAFETY: exclusive live allocations from Local::storage, with
            // no intervening dispatch. New just allocated all record fields.
            unsafe {
                pair.owner.header_mut().generation = next;
                let header = pair.backing.header_mut();
                header.generation = next + 1;
                // Match the physical layout of a copied list. LIST already
                // denotes slots, so discard only the UNIT layout receipt.
                header.type_id = TypeId::LIST;
                header.flags.remove(ObjectFlags::HAS_REFS);
                record.data_ptr().cast::<Value>().add(index).write(value);
            }
            #[cfg(feature = "heap_census")]
            {
                state.heap.census_reissue(&pair.owner);
                state.heap.census_reissue(&pair.backing);
            }
            fields[index] = Some(super::records::Field::reissued(pair));
            state.set_reg(root, Value::unit());
            next += 2;
        }
        state.set_reg(plan.output, state.get_reg(dst));
        if exclusive {
            // Every grant now describes a retired generation. Consume them
            // here instead of marking them for a futile release at Ret.
            // The record ticket below owns the new identities separately.
            let locals = &mut state.transient.local_lists;
            locals.active.clear();
            locals.depth = 0;
        }
        for &(reg, length) in &plan.drops[..plan.count] {
            if !exclusive && let Some(len) = length {
                let value = state.get_reg(reg);
                if value.is_regular_ptr() {
                    state
                        .transient
                        .local_lists
                        .dropped(depth, reg, value, u64::from(len));
                }
            }
            cbgr::retire_typed_slot(state, reg);
        }
        state.set_pc(plan.resume);
        state.global_instruction_count += charged;
        Self::transferred(state, &record, fields);
        Some(())
    }
}
