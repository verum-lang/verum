//! Execute a complete, nonescaping record lifetime. The ordinary plan
//! supplies the constructor, method and both return edges. No private
//! write becomes visible until the entire continuation can be committed.
use super::super::super::{Cleanup, Schedule};
use super::{Cursor, Maybe, Opcode, Reg, Value};
use super::{Flag, InterpreterState, env_flags, extended, transient};
use crate::{
    bytecode::decode_instruction,
    instruction::{ExtendedSubOpcode as Ext, Instruction as I},
};
use crate::{
    interpreter::dispatch_table::handlers::{cbgr, cbgr_helpers},
    interpreter::{
        bound_cache::prefix::Plan as Call, dispatch_table::may_publish, registers::GEN_MAX,
    },
    module::FunctionId,
};

const MAX_TURNS: usize = 64;

// Keep the bounded scratch window out of the hot dispatch frame. Every
// item and the terminal comparison are derived by the ordinary producer.
#[cold]
#[inline(never)]
fn schedule(
    cursor: &Cursor,
    fields: &[Value],
    reads: [u32; 2],
    store: u32,
    resume: u32,
) -> Maybe<Schedule> {
    let mut out = [Value::unit(); MAX_TURNS];
    let (items, inputs, flag) = payloads(cursor, fields, reads, store, &mut out)?;
    Some(Schedule {
        items: items.iter().copied().collect(),
        inputs,
        flag,
        resume,
    })
}

/// Follow the already linked producer until its own comparison takes the
/// other successor. A bounded prefix alone is not an admissible trace.
fn payloads<'a>(
    cursor: &Cursor,
    fields: &[Value],
    reads: [u32; 2],
    store: u32,
    out: &'a mut [Value; MAX_TURNS],
) -> Maybe<(&'a [Value], [Value; 2], Value)> {
    if !reads.contains(&store) {
        return None;
    }
    let mut inputs = [
        *fields.get(reads[0] as usize)?,
        *fields.get(reads[1] as usize)?,
    ];
    if !inputs.iter().all(|v| v.is_inline_int()) {
        return None;
    }
    for count in 0..=MAX_TURNS {
        let mut branch = None;
        let Some(values) = cursor.advance(Value::unit(), inputs, &mut branch) else {
            let flag = branch?;
            return (count > 0).then_some((&out[..count], inputs, flag));
        };
        *out.get_mut(count)? = values.read(cursor.payload);
        for (key, value) in reads.into_iter().zip(&mut inputs) {
            if key == store {
                *value = values.computed;
            }
        }
    }
    None
}

// The typed operand comes from the already verified transfer declaration.
// Compare it as bytes on both arms, without decoding arbitrary nested types.
fn cleanup(
    code: &[u8],
    after_test: u32,
    condition: Reg,
    receiver: Reg,
    landing: u32,
    ty: &[u8],
) -> Maybe<u32> {
    let mut pc = after_test as usize;
    if *code.get(pc)? != Opcode::JmpIf as u8 {
        return None;
    }
    let I::JmpIf { cond, offset } = decode_instruction(code, &mut pc).ok()? else {
        return None;
    };
    if cond != condition || offset <= 0 {
        return None;
    }
    let drop_at = |mut p: usize| -> Maybe<usize> {
        if code.get(p..)?.get(..2)? != [Opcode::Extended as u8, Ext::DropTyped.to_byte()] {
            return None;
        }
        p += 2;
        if crate::encoding::decode_reg(code, &mut p).ok()? != receiver
            || !code.get(p..)?.starts_with(ty)
        {
            return None;
        }
        p.checked_add(ty.len())
    };
    pc = drop_at(pc.checked_add(offset as usize)?)?;
    if *code.get(pc)? != Opcode::TryEnd as u8 || *code.get(pc + 1)? != Opcode::Jmp as u8 {
        return None;
    }
    pc += 1;
    let I::Jmp { offset } = decode_instruction(code, &mut pc).ok()? else {
        return None;
    };
    if pc != landing as usize || offset <= 0 {
        return None;
    }
    let resume = pc.checked_add(offset as usize)?;
    let tail = drop_at(pc)?;
    if resume >= code.len()
        || code.get(tail..resume)? != [Opcode::Extended as u8, Ext::RethrowException.to_byte()]
    {
        return None;
    }
    resume.try_into().ok()
}

/// The caller checked the identity-transfer plan, its sole registered
/// receiver alias, and the selected binding at `header`. New is paid. A
/// false return leaves every instruction, allocation and lifetime pending.
#[inline(never)]
pub(in crate::interpreter::dispatch_table::handlers) fn closed_route(
    state: &mut InterpreterState,
    call: &Call,
    header: u32,
    landing: u32,
    writes: u64,
    transfer_width: u16,
    due: u64,
    fields: &[Value],
    transfer: FunctionId,
) -> bool {
    let mut attempt = || -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let depth = state.call_stack.depth();
        if depth <= 1
            || !call.can_repeat()
            || call.receiver.0 >= frame.reg_count
            || call.receiver == call.dst
            || !state.call_stack.can_push()
            || !super::super::super::eligible(state, call.target)
            || state.transient.pending_projection()
            || state.transient.growth.is_some()
            || state.pending_deref_receiver.is_some()
            || state.pending_call_witness.is_some()
            || state.method_profile.is_some()
            || state
                .exception_handlers
                .peek()
                .is_some_and(|handler| handler.stack_depth > depth)
            || env_flags::dispatch_trace_mask() != 0
            || env_flags::is_set(Flag::TraceExceptions)
            || env_flags::is_set(Flag::TrapSelfref)
            || env_flags::is_set(Flag::TraceDeref)
            || !state.config.cbgr_enabled
            || state.safepoint_next_threshold != 0
            || state.config.cancel_flag.is_some()
            || call.registers < transfer_width
            || call.registers != state.module.get_function(call.target)?.register_count
            || env_flags::is_set(Flag::TraceCalls)
            || env_flags::is_set(Flag::TraceMatchtag)
            || env_flags::is_set(Flag::TraceGvd)
        {
            return None;
        }
        let index = call.target.0 as usize % super::super::super::Cache::SLOTS;
        let (key, plan) = state.transient.iterations.slots.get(index)?.as_ref()?;
        let plan = plan.as_deref()?;
        let update = plan.store?;
        let sum = update.result?;
        let compute = update.compute?;
        if *key != call.target
            || plan.owner != Reg(0)
            || sum.fields != 1
            || compute.dst != update.src
        {
            return None;
        }
        let step = transient::warm_return::<true>(
            state,
            call,
            sum.end,
            sum.dst,
            sum.type_id,
            sum.tag,
            landing,
        )?;
        let terminal = plan.exit.as_ref()?;
        if terminal.field == update.field {
            return None;
        }
        let test = *fields.get(terminal.field as usize)?;
        if !test.is_bool() {
            return None;
        }
        let path = terminal.paths[usize::from(test.is_truthy())]?;
        let empty = path.result;
        if empty.fields != 0 || empty.type_id != sum.type_id || empty.tag == sum.tag {
            return None;
        }
        let exit = transient::warm_return::<false>(
            state,
            call,
            empty.end,
            empty.dst,
            empty.type_id,
            empty.tag,
            landing,
        )?;
        if exit.condition != step.condition
            || exit.condition == call.receiver
            || exit.condition == call.dst
        {
            return None;
        }
        let key = Cleanup {
            caller: frame.function,
            after_new: frame.pc,
            transfer,
            producer: call.target,
            payload: step.payload?,
            productive_end: sum.end,
            terminal_site: path.site,
            inputs: [
                fields.get(plan.fields[0] as usize)?.bits(),
                fields.get(plan.fields[1] as usize)?.bits(),
            ],
            header,
            landing,
            after_test: exit.end,
            condition: exit.condition,
            receiver: call.receiver,
        };
        let cache = &mut state.transient.iterations.cleanups;
        let slot = cache.slot(key.caller.0 ^ header, key, || {
            // The admitted image fixes the productive constructor and
            // each terminal site. Validate the exact pair once, including
            // when both terminal branches lead to the same consumer.
            for constructor in [sum, empty] {
                extended::validate_make_variant_typed(
                    &state.module,
                    constructor.type_id,
                    constructor.tag,
                    constructor.fields,
                )
                .ok()?;
            }
            let f = state.module.get_function(key.caller)?;
            let code = state
                .module
                .bytecode
                .get(f.bytecode_offset as usize..)?
                .get(..f.bytecode_length as usize)?;
            // The checked transfer restricts the signature to a closed
            // head and a bounded list of concrete arguments. Encode once.
            let ty = &state.module.get_function(transfer)?.return_type;
            let mut operand = Default::default();
            crate::bytecode::encode_type_ref(ty, &mut operand);
            if !code.get(header as usize + 2..)?.starts_with(&operand) {
                return None;
            }
            let resume = cleanup(
                code,
                exit.end,
                exit.condition,
                call.receiver,
                landing,
                &operand,
            )?;
            let cursor = Cursor {
                reverse: plan.reverse,
                relation: plan.relation,
                jump_on: plan.jump_on,
                compute,
                payload: plan.payload(key.payload)?,
            };
            schedule(&cursor, fields, plan.fields, update.field, resume)
        })?;
        let &Schedule {
            ref items,
            inputs,
            flag,
            resume,
        } = state.transient.iterations.cleanups.selected(slot)?.1;
        if resume <= header || step.end >= landing || exit.end >= landing {
            return None;
        }
        let body = step.edge?.closed_body(
            state,
            header,
            call.receiver,
            [call.dst, step.condition, step.projection?],
            items.as_slice(),
            writes,
        )?;
        let count = items.len() as u64;
        if !state
            .transient
            .local_lists
            .permits_owner_prefix(state, writes | body.written(), body.accessed())
            || !body.accepts_slots()
            || state
                .registers
                .get_generation(frame.reg_base + u32::from(call.receiver.0))
                >= GEN_MAX
            || !state.registers.can_repeat_with_calls(
                state.registers.top() as u32,
                call.registers,
                u16::try_from(count + 2).ok()?,
                body.frame_increments(),
            )
        {
            return None;
        }
        // New was already paid. Prefix includes the identity and TryBegin.
        // The body includes the rename, not the projection. IsVar is the
        // last instruction of the empty-result proof. Add JmpIf and cleanup.
        let turn = (8 + u64::from(plan.count)).checked_add(step.distance)?;
        let end = due
            .checked_add(turn.checked_mul(count)?)?
            .checked_add(body.steps())?
            .checked_add(5 + u64::from(path.steps))?
            .checked_add(exit.distance)?
            .checked_add(4)?;
        let turns = u16::try_from(count).ok()?;
        let first = plan.first;
        let caller = frame.reg_base;
        let base = state.registers.top() as u32;
        let slot = caller + u32::from(call.receiver.0);
        let receiver =
            cbgr_helpers::encode_cbgr_ref_mut(slot, state.registers.get_generation(slot));
        let publish = body.seal();
        if (state.config.max_instructions != 0 && end > state.config.max_instructions)
            || !may_publish(state, state.global_instruction_count, end)
        {
            return None;
        }
        // This is the sole commit point. A vacancy failure is still a
        // normal New, with its decoded operands and paid PC intact.
        // A previous call may have populated the plans in a different
        // frame. Stage this frame's grant even on its first use. No
        // receiver history changes on a failed allocation.
        let grant = state.call_stack.stage_nested_receiver(call.receiver)?;
        let (_, bits) = state.heap.closed_owner(fields.len(), turns, |addr| {
            !state.cbgr_mutable_ptrs.contains(&addr)
                && !state.cbgr_allocations.contains(
                    &addr.wrapping_sub(verum_common::layout::ALLOCATION_HEADER_SIZE as usize),
                )
        })?;
        grant();
        let registers = &mut state.registers;
        // Transfer, productive calls and the empty call all reuse the same
        // dead window. Charge all lifetimes independently, even when the
        // last frame overwrites a narrower transfer's visible bits.
        registers.retire_repeated_frame(base, transfer_width, 1, None);
        registers.retire_repeated_frame(base, call.registers, turns, step.retirement);
        registers.retire_repeated_frame(base, call.registers, 1, exit.retirement);
        registers.set(base, Reg(0), receiver);
        for (reg, value) in first.into_iter().zip([inputs[0], inputs[1], flag]) {
            registers.set(base, reg, value);
        }
        for &reg in &path.writes[..usize::from(path.live)] {
            registers.set(base, reg, test);
        }
        registers.set(base, empty.dst, bits);
        for &reg in &exit.copies[..usize::from(exit.count)] {
            registers.set(base, reg, bits);
        }
        if let Some(reg) = exit.retirement {
            registers.set(base, reg, Value::unit());
        }
        publish(registers);
        // The empty result discharges IsVar, takes the cleanup edge and
        // drops the sole owner. No handler or temporary survives TryEnd.
        registers.set(caller, call.dst, Value::unit());
        registers.set(caller, exit.condition, Value::from_bool(true));
        cbgr::retire_register(registers, caller, call.receiver);
        state.context_stack.end_scope(depth + 1);
        #[cfg(feature = "heap_census")]
        state.heap.census_closed_iteration(
            key.caller,
            header,
            call.target,
            turns,
            end - state.global_instruction_count + 1,
        );
        state.global_instruction_count = end;
        state.set_pc(resume);
        #[cfg(feature = "dispatch_samples")]
        crate::interpreter::samples::region("iteration_closed_owner");
        Some(())
    };
    attempt().is_some()
}

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/owner_cycle.rs"]
mod tests;
