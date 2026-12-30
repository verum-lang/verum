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
    interpreter::dispatch_table::handlers::{cbgr, cbgr_helpers, list_storage::DirectStores, memory_collections::Locals},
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
    writes: crate::interpreter::registers::SlotSet<'_>,
    transfer_width: u16,
    due: u64,
    fields: &[Value],
    transfer: FunctionId,
) -> bool {
    // Exactly one failed stage per New. Keep the diagnostic outside live
    // loans, the loop over projected payloads and the successful commit.
    #[cfg(feature = "heap_census")]
    let reason = core::cell::Cell::new("closed_refuse_frame");
    macro_rules! phase {
        ($name:literal) => {
            #[cfg(feature = "heap_census")]
            reason.set(concat!("closed_refuse_", $name));
        };
        ($name:literal, $check:expr) => {{
            phase!($name);
            $check
        }};
    }
    let mut attempt = || -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let depth = state.call_stack.depth();
        if !call.can_repeat()
            || call.receiver.0 >= frame.reg_count
            || call.receiver == call.dst
            || !state.call_stack.can_push()
            || phase!("ineligible", !super::super::super::eligible(state, call.target))
            || phase!("pending", state.transient.pending_projection())
            || state.transient.growth.is_some()
            || state.pending_deref_receiver.is_some()
            || state.pending_call_witness.is_some()
            || phase!("observer", state.method_profile.is_some())
            || state
                .exception_handlers
                .peek()
                .is_some_and(|handler| handler.stack_depth > depth)
            || env_flags::dispatch_trace_mask() != 0
            || env_flags::is_set(Flag::TraceExceptions)
            || env_flags::is_set(Flag::TrapSelfref)
            || env_flags::is_set(Flag::TraceDeref)
            || phase!("cbgr", !state.config.cbgr_enabled)
            || phase!("safepoint", state.safepoint_next_threshold != 0)
            || phase!("cancel", state.config.cancel_flag.is_some())
            || phase!("width", call.registers < transfer_width)
            || call.registers != state.module.get_function(call.target)?.register_count
            || phase!("trace", env_flags::is_set(Flag::TraceCalls))
            || env_flags::is_set(Flag::TraceMatchtag)
            || env_flags::is_set(Flag::TraceGvd)
        {
            return None;
        }
        phase!("producer_slot");
        let index = call.target.0 as usize % super::super::super::Cache::SLOTS;
        let (key, plan) = state.transient.iterations.slots.get(index)?.as_ref()?;
        phase!("producer_plan");
        let plan = plan.as_deref()?;
        phase!("producer_shape");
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
        phase!("warm_payload");
        let step = transient::warm_return::<true>(
            state,
            call,
            sum.end,
            sum.dst,
            sum.type_id,
            sum.tag,
            landing,
        )?;
        phase!("terminal_shape");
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
        phase!("warm_empty");
        let exit = transient::warm_return::<false>(
            state,
            call,
            empty.end,
            empty.dst,
            empty.type_id,
            empty.tag,
            landing,
        )?;
        phase!("condition");
        if exit.condition != step.condition
            || exit.condition == call.receiver
            || exit.condition == call.dst
        {
            return None;
        }
        phase!("cleanup_input");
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
        // A cached negative proof also returns a slot. Keep the original
        // failure entered by a cold proof until selected() accepts it.
        phase!("cleanup_cache");
        let slot = cache.slot(key.caller.0 ^ header, key, || {
            // The admitted image fixes the productive constructor and
            // each terminal site. Validate the exact pair once, including
            // when both terminal branches lead to the same consumer.
            phase!("constructors");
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
            phase!("transfer_type");
            let ty = &state.module.get_function(transfer)?.return_type;
            let mut operand = Default::default();
            crate::bytecode::encode_type_ref(ty, &mut operand);
            if !code.get(header as usize + 2..)?.starts_with(&operand) {
                return None;
            }
            phase!("cleanup_edge");
            let resume = cleanup(
                code,
                exit.end,
                exit.condition,
                call.receiver,
                landing,
                &operand,
            )?;
            phase!("schedule");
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
        phase!("landing");
        if resume <= header || step.end >= landing || exit.end >= landing {
            return None;
        }
        phase!("projection_edge");
        let edge = step.edge?;
        let turns = u16::try_from(items.len()).ok()?;
        phase!("projection_link");
        let stores = edge.owner_stores(state, items.len())?;
        let first = plan.first;
        let caller = frame.reg_base;
        let base = state.registers.top() as u32;
        let place = caller + u32::from(call.receiver.0);
        let generation = state.registers.get_generation(place);
        phase!("receiver_generation");
        if generation >= GEN_MAX {
            return None;
        }
        let receiver = cbgr_helpers::encode_cbgr_ref_mut(place, generation);
        // New was already paid. Charge every complete iteration and the
        // terminal branch plus cleanup. The dynamic body cost comes from
        // only the blocks and callees reached during the preview.
        phase!("clock");
        let turn = (8 + u64::from(plan.count)).checked_add(step.distance)?;
        let overhead = due
            .checked_add(turn.checked_mul(u64::from(turns))?)?
            .checked_add(5 + u64::from(path.steps))?
            .checked_add(exit.distance)?
            .checked_add(4)?;
        phase!("prefix_budget");
        if state.config.max_instructions != 0 && overhead > state.config.max_instructions {
            return None;
        }
        // The same exclusive loan covers the producer, every tentative SetE
        // and the vacancy check. A late refusal leaves the original New paid
        // and neither a list mutation nor a receiver grant behind.
        #[cfg(feature = "heap_census")]
        let mut terminal_calls = Default::default();
        let ((publish, end), bits) = DirectStores::run_owner(
            state,
            call.receiver,
            fields.len(),
            turns,
            stores,
            #[cfg(feature = "heap_census")]
            &reason,
            |s, journal| {
                phase!("schedule_changed");
                let schedule = s.transient.iterations.cleanups.selected(slot)?.1;
                phase!("body");
                let body = edge.stage_body(
                    s,
                    header,
                    call.receiver,
                    [call.dst, step.condition, step.projection?],
                    schedule.items.as_slice(),
                    writes,
                    journal,
                )?;
                phase!("total_clock");
                let end = overhead.checked_add(body.steps())?;
                if phase!("owner_conflict", !body.permits_owner(s, writes))
                    || phase!("slots", !body.accepts_slots())
                    || phase!("generation", !s.registers.can_repeat_with_calls(
                        base,
                        call.registers,
                        turns.checked_add(2)?,
                        body.frame_increments(),
                    ))
                    || phase!("budget", s.config.max_instructions != 0 && end > s.config.max_instructions)
                    || phase!("poll", !may_publish(s, s.global_instruction_count, end))
                {
                    return None;
                }
                #[cfg(feature = "heap_census")]
                {
                    terminal_calls = body.terminal_calls();
                }
                Some((body.seal(), end))
            },
        )?;
        if depth == 1 {
            // Every productive call and the terminal call issue the same
            // mutable root loan. The grant bits are already set, but an
            // earlier shared forward must still be revoked. With no calls
            // out to the VM this history update is idempotent.
            Locals::issuing_receiver(state, call.receiver, None);
        }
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
        #[cfg(feature = "heap_census")]
        for (pc, target, reason, visits) in terminal_calls.into_iter().flatten() {
            state.heap.record_probe(key.caller, pc, target, reason, visits);
        }
        #[cfg(feature = "dispatch_samples")]
        crate::interpreter::samples::region("iteration_closed_owner");
        Some(())
    };
    let committed = attempt().is_some();
    #[cfg(feature = "heap_census")]
    if !committed && let Some(frame) = state.call_stack.current() {
        state.heap.census_iteration_probe(frame.function, header, call.target, reason.get());
    }
    committed
}

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/owner_cycle.rs"]
mod tests;
