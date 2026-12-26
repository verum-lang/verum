//! A returned sum may die at the tag test or after one scalar extraction.
//! This is a proof about *both* frames, never a property of the opcode alone.
//! Plans cache only bytecode facts. Ownership starts with an actual successful
//! allocation and never crosses a dispatch boundary or a fault.

mod consumer;

use super::{
    heap::{OBJECT_HEADER_SIZE, Object},
    state::InterpreterState,
};
use crate::{
    bytecode::decode_instruction,
    drop_plan::{self, DropPlan},
    instruction::{Instruction, Reg},
    module::{FunctionId, VbcModule},
    types::{TypeId, TypeRef},
    value::Value,
};
use std::sync::{Arc, Weak};
use verum_common::{List, Maybe};

#[derive(Clone, Copy, Eq, PartialEq)]
struct Site {
    producer: FunctionId,
    after_make: u32,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    arity: u32,
    caller: FunctionId,
    resume: u32,
    result: Reg,
}

#[derive(Clone, Copy)]
struct Plan {
    payload: Maybe<Reg>,
    after_use: u32,
    distance: u64,
    direct_operand: Maybe<u16>,
}

#[derive(Clone, Copy)]
struct Ticket {
    bits: u64,
    generation: u32,
    epoch: u16,
    base: u32,
    caller: FunctionId,
    result: Reg,
    arity: u32,
    after_use: u32,
    due: u64,
    direct_operand: Maybe<u16>,
}

#[derive(Default)]
pub(super) struct Sites {
    module: Weak<VbcModule>,
    verified: usize,
    active: bool,
    cache: List<Maybe<(Site, Maybe<Plan>)>>,
    pending: Maybe<Ticket>,
    pub(super) leaves: super::dispatch_table::handlers::scalar_leaf::Cache,
    pub(super) iterations: super::dispatch_table::handlers::iteration::Cache,
    pub(super) indexed_reads: super::dispatch_table::handlers::scalar_run::ReadCache,
}

impl Sites {
    pub(super) fn admit(&mut self, module: &Arc<VbcModule>, verified: usize) {
        self.leaves = Default::default();
        self.iterations = Default::default();
        self.indexed_reads = Default::default();
        self.module = Arc::downgrade(module);
        self.verified = verified;
    }

    pub(super) fn enter(&mut self, depth: usize, module: &Arc<VbcModule>) -> bool {
        let saved = self.active;
        self.cancel();
        self.active = depth == 0 && !saved && self.module.as_ptr() == Arc::as_ptr(module);
        saved
    }

    pub(super) fn leave(&mut self, saved: bool) {
        self.cancel();
        self.active = saved;
    }

    pub(super) fn cancel(&mut self) {
        self.pending = None;
    }

    fn plan(&mut self, module: &VbcModule, site: Site) -> Maybe<Plan> {
        if site.producer.0 as usize >= self.verified || site.caller.0 as usize >= self.verified {
            return None;
        }
        // Keep negative proofs as well as positive ones. Colliding hot sites
        // must never evict each other and decode both bodies on every turn.
        // Bound cold analysis per image and probes per instruction. A full
        // cluster keeps normal heap ownership, with no further analysis.
        const SLOTS: usize = 256;
        const PROBES: usize = 8;
        if self.cache.is_empty() {
            self.cache.resize(SLOTS, None);
        }
        let hash = site.caller.0.wrapping_mul(31)
            ^ site.resume
            ^ site.producer.0.wrapping_mul(17)
            ^ site.after_make.rotate_left(3);
        for offset in 0..PROBES {
            let slot = &mut self.cache[(hash as usize).wrapping_add(offset) % SLOTS];
            match slot {
                Some((key, plan)) if *key == site => return *plan,
                Some(_) => continue,
                None => {
                    let plan = prove(module, site);
                    *slot = Some((site, plan));
                    return plan;
                }
            }
        }
        None
    }
}

pub(super) fn verified_entry(state: &InterpreterState, function: FunctionId) -> bool {
    (function.0 as usize) < state.transient.verified && eligible(state)
}

fn eligible(state: &InterpreterState) -> bool {
    state.transient.active
        && state.registers.direct_access()
        && !state.grad_recording
        && state.scalar_recording.is_none()
        && state.current_generator.is_none()
        && state.awaiting_task.is_none()
        && state.executing_task.is_none()
        && state.current_exception.is_none()
        && state.cbgr_diagnostics.is_none()
        && state.gpu_thread_ctx.is_none()
        && state.transient.module.as_ptr() == Arc::as_ptr(&state.module)
}

/// Called only from MakeVariantTyped, after initialization of the shell.
pub(super) fn produced(
    state: &mut InterpreterState,
    object: &Object,
    dst: Reg,
    owner: TypeId,
    tag: u32,
    arity: u32,
) {
    state.transient.cancel();
    if arity > 1 || !eligible(state) {
        return;
    }
    let (Some(frame), Some(parent)) = (state.call_stack.current(), state.call_stack.parent())
    else {
        return;
    };
    if frame.caller_base != parent.reg_base
        || frame.return_reg.0 >= parent.reg_count
        || parent.reg_base.checked_add(u32::from(parent.reg_count)) != Some(frame.reg_base)
    {
        return;
    }
    let key = Site {
        producer: frame.function,
        after_make: frame.pc,
        dst,
        owner,
        tag,
        arity,
        caller: parent.function,
        resume: frame.return_pc,
        result: frame.return_reg,
    };
    let Some(plan) = state.transient.plan(&state.module, key) else {
        return;
    };
    if let Some(src) = plan.payload {
        if src.0 >= frame.reg_count {
            return;
        }
        let value = state.get_reg(src);
        if !(value.is_int() || value.is_bool() || value.is_float() || value.is_unit()) {
            return;
        }
    }
    let Some(due) = state.global_instruction_count.checked_add(plan.distance) else {
        return;
    };
    let value = state.get_reg(dst);
    state.transient.pending = Some(Ticket {
        bits: value.to_bits(),
        generation: object.generation(),
        epoch: object.epoch(),
        base: parent.reg_base,
        caller: key.caller,
        result: key.result,
        arity,
        after_use: plan.after_use,
        due,
        direct_operand: plan.direct_operand,
    });
}

/// This is the only release point. Until the final read has succeeded, the
/// original representation, error behavior and ownership all remain intact.
#[inline]
pub(super) fn consumed(state: &mut InterpreterState, reg: Reg, value: Value, arity: u32) {
    let Some(ticket) = &state.transient.pending else {
        return;
    };
    if state.global_instruction_count < ticket.due {
        return;
    }
    let t = *ticket;
    state.transient.cancel();
    if state.global_instruction_count != t.due
        || reg != t.result
        || t.arity != arity
        || value.to_bits() != t.bits
        || !eligible(state)
    {
        return;
    }
    let Some(frame) = state.call_stack.current() else {
        return;
    };
    if frame.function != t.caller
        || frame.reg_base != t.base
        || frame.pc != t.after_use
        || state.get_reg(reg).to_bits() != t.bits
    {
        return;
    }
    // The plan stores only an obligation, never a cached permission.
    // Check it at the release point, including after a reset or a cold miss.
    if let Some(pc) = t.direct_operand
        && (frame.operand_end != u32::MAX
            || !super::dispatch_table::handlers::direct_calls::Sites::reads_only_arguments(
                state, t.caller, pc,
            ))
    {
        return;
    }
    let payload = value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let Some(object) = state.heap.get_object(payload) else {
        return;
    };
    if object.generation() != t.generation || object.epoch() != t.epoch {
        return;
    }
    state.set_reg(reg, Value::unit());
    // SAFETY: the producer only moves this fresh shell within its private,
    // now popped frame. The consumer proof excludes aliases and all further
    // reads of this slot. The selected branch owns no destructor or handle.
    unsafe { state.heap.free(object) };
}

#[cold]
fn prove(module: &VbcModule, site: Site) -> Maybe<Plan> {
    let producer = module.get_function(site.producer)?;
    let caller = module.get_function(site.caller)?;
    if !consumer::private_slots(module, producer) {
        return None;
    }
    let DropPlan::Sum { owner, variants } = drop_plan::build(module, &producer.return_type).ok()?
    else {
        return None;
    };
    if owner != site.owner {
        return None;
    }
    let (_, fields) = variants.iter().find(|(tag, _)| *tag == site.tag)?;
    if fields.len() != site.arity as usize || fields.iter().any(|f| !matches!(f, DropPlan::Ignore))
    {
        return None;
    }

    let start = producer.bytecode_offset as usize;
    let body = module
        .bytecode
        .get(start..start.checked_add(producer.bytecode_length as usize)?)?;
    let mut pc = site.after_make as usize;
    let mut last = site.dst;
    let mut payload = None;
    // The one payload store must be the first instruction and use a
    // different slot. Thereafter the shell can only move or be returned.
    for distance in 1..=16u64 {
        match decode_instruction(body, &mut pc).ok()? {
            Instruction::SetVariantData {
                variant,
                field: 0,
                value,
            } if distance == 1 && site.arity == 1 && variant == last && value != last => {
                payload = Some(value);
            }
            Instruction::Mov { dst, src } if src == last && Some(dst) != payload => last = dst,
            Instruction::DropTyped {
                src,
                type_ref: TypeRef::Concrete(ty),
            } if Some(src) == payload
                && matches!(ty, TypeId::INT | TypeId::BOOL | TypeId::F64 | TypeId::UNIT) => {}
            Instruction::Jmp { offset } if offset >= 0 => pc = pc.checked_add(offset as usize)?,
            Instruction::Ret { value }
                if value == last && payload.is_some() == (site.arity == 1) =>
            {
                let (end, reads, direct_operand) = consumer::last_use(
                    module,
                    caller,
                    site.resume as usize,
                    site.result,
                    site.tag,
                    site.arity as usize,
                )?;
                return Some(Plan {
                    payload,
                    after_use: u32::try_from(end).ok()?,
                    distance: distance + reads,
                    direct_operand,
                });
            }
            _ => return None,
        }
    }
    None
}
