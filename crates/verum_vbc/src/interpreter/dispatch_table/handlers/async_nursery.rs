//! Async and nursery operation handlers for VBC interpreter dispatch.
//!
//! Handles: Spawn (0xA0), Await (0xA1), Select (0xA3), Join (0xA4),
//! FutureReady (0xA5), FutureGet (0xA6), AsyncNext (0xA7),
//! NurseryInit (0xA8), NurserySpawn (0xA9), NurseryAwait (0xAA),
//! NurseryCancel (0xAB), NurseryConfig (0xAC), NurseryError (0xAD)

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::{GeneratorId, InterpreterState, NurseryDeadlineState, NurseryStatus, TaskId, TaskStatus};
use super::super::DispatchResult;
use super::super::{
    alloc_list_from_values, dispatch_loop_table_with_entry_depth,
    execute_pending_task,
};
use super::bytecode_io::*;
use super::string_helpers::alloc_string_value;
use crate::instruction::Reg;
use crate::module::FunctionId;
use crate::value::Value;

// ============================================================================
// Task ID Encoding
// ============================================================================

/// Sentinel offset for task handle encoding.
/// Task IDs are stored as (TASK_ID_BASE - task_id) to produce large negative
/// values that never collide with regular computation results.
const TASK_ID_BASE: i64 = -0x5A5C_0000_0000_0000; // "TASC" in hex, always negative

/// Encode a TaskId as a sentinel-tagged i64 value.
pub(in super::super) fn encode_task_id(id: TaskId) -> i64 {
    TASK_ID_BASE - id.0 as i64
}

/// Try to decode a sentinel-tagged i64 value as a TaskId.
/// Returns None if the value is not a task handle.
pub(in super::super) fn decode_task_id(val: i64) -> Option<TaskId> {
    if val <= TASK_ID_BASE && val > TASK_ID_BASE - 1_000_000_000 {
        Some(TaskId((TASK_ID_BASE - val) as u64))
    } else {
        None
    }
}

// ============================================================================
// Async Operations
// ============================================================================

/// Spawn (0xA0) - Spawn an async task (deferred execution).
pub(in super::super) fn handle_spawn(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    spawn(state, false)
}

pub(super) fn spawn(
    state: &mut InterpreterState, witnessed: bool,
) -> InterpreterResult<DispatchResult> {
    // Honour the `[runtime].futures` feature gate from verum.toml.
    // When the user opted out of futures the dispatch handler must
    // refuse the operation rather than silently spawning a task the
    // host promised wouldn't run. Before this gate the
    // `futures_enabled` config field was inert — opt-out was
    // declared but unenforced.
    if !state.config.futures_enabled {
        return Err(InterpreterError::Panic {
            message: "futures disabled by [runtime].futures = false in verum.toml — \
                 spawn is unavailable in this build"
                .to_string(),
        });
    }
    if witnessed && state.module.header.version_minor < crate::format::WITNESSED_SPAWN_VERSION {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "deferred spawn witnesses require VBC 2.78".into(),
        });
    }
    let dst = read_reg(state)?;
    let raw = u32::try_from(read_varint(state)?).map_err(|_| InterpreterError::InvalidBytecode {
        pc: state.pc() as usize, message: "invalid spawn target".into(),
    })?;
    let func_id = state.module.resolve_band_id(raw).unwrap_or(FunctionId(raw));
    let expected = state.module.get_function(func_id)
        .ok_or(InterpreterError::FunctionNotFound(func_id))?.type_params.len();
    let count = if witnessed { read_varint(state)? } else { 0 };
    if count != expected as u64 || (witnessed && !(1..=u64::from(u16::MAX)).contains(&count)) {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "spawn witness count differs from target declaration".into(),
        });
    }
    let mut witnesses = Vec::with_capacity(expected.min(16));
    for _ in 0..count {
        let operand = read_type_ref(state)?;
        let resolved = state.resolve_generic_witness(&operand)?;
        if !crate::mono::is_concrete_type(&resolved) {
            return Err(InterpreterError::InvalidBytecode {
                pc: state.pc() as usize, message: "spawn requires a concrete argument for each target type parameter".into(),
            });
        }
        witnesses.push(resolved);
    }
    let args = read_reg_range(state)?;
    let target = state.module.get_function(func_id).ok_or(InterpreterError::FunctionNotFound(func_id))?;
    if target.params.len() != usize::from(args.count) || target.register_count < u16::from(args.count) {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "spawn argument count differs from target declaration".into(),
        });
    }
    let validity = if let Some(frame) = state.call_stack.current() {
        let caller = state.module.get_function(frame.function)
            .ok_or(InterpreterError::FunctionNotFound(frame.function))?;
        state.module.validate_parameter_call(caller, target)
    } else {
        crate::parameter_convention::validate_body(target)
    };
    validity.map_err(|message| InterpreterError::InvalidBytecode {
        pc: state.pc() as usize, message: message.into_string(),
    })?;
    let call = super::super::super::state::SpawnCall {
        parameters_checked: true, witnesses: witnesses.into_boxed_slice(),
    };
    let nursery = current_nursery(state);
    if let Some(id) = nursery { require_open_nursery(state, id)?; }

    // Collect arguments (register base may change when task runs later)
    let mut arg_values = Vec::with_capacity(args.count as usize);
    for i in 0..args.count {
        let reg = Reg(args.start.0 + i as u16);
        arg_values.push(state.get_reg(reg));
    }

    // Snapshot current context stack for the spawned task to inherit
    let parent_contexts = state.context_stack.clone_entries();

    // Register task in the queue -- deferred, NOT executed
    let task_id = state
        .tasks
        .spawn_function(func_id, arg_values, parent_contexts, call);
    if let Some(id) = nursery {
        state.tasks.get_mut(task_id).expect("submitted task").nursery = Some(id);
        state.nurseries.get_mut(id).expect("entered nursery").attach_task(task_id, func_id);
    }

    state.set_reg(dst, Value::from_i64(encode_task_id(task_id)));

    Ok(DispatchResult::Continue)
}

/// Let the oldest ready task take a turn, or return the current child to its scheduler.
pub(in super::super) fn handle_async_yield(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    if let Some(id) = check_child_deadline(state)? {
        state.tasks.get_mut(id).expect("running child").nursery_deadline_state = NurseryDeadlineState::Yielded;
    }
    if state.executing_task.is_some() {
        state.turn_yielded = true;
    } else if state.coop_pump_depth < super::net_runtime::MAX_COOP_PUMP_DEPTH {
        state.coop_pump_depth += 1;
        super::net_runtime::pump_one_ready_task(state);
        state.coop_pump_depth -= 1;
        state.blocking_pools.check_dispatch()?;
    }
    Ok(DispatchResult::Continue)
}

/// Await (0xA1) - Await an async task.
pub(in super::super) fn handle_await(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let retry_pc = state.pc() - 1;
    let dst = read_reg(state)?;
    let task_reg = read_reg(state)?;
    let value = state.get_reg(task_reg);
    let Some(id) = value.try_as_i64().and_then(decode_task_id) else {
        state.set_reg(dst, value);
        return Ok(DispatchResult::Continue);
    };
    let timed = check_child_deadline(state)?.is_some();
    if let Some(result) = super::super::task_turn::task_result(state, id, retry_pc)? {
        state.set_reg(dst, result);
    } else if timed {
        // The awaited handle may belong to another scope. Its completion must
        // not be the only event that can wake a child with its own deadline.
        state.waiting_for = None;
    }
    Ok(DispatchResult::Continue)
}

/// Select (0xA3) - Wait for the first of multiple futures to complete.
pub(in super::super) fn handle_select(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // T1131 — THE CONTRACT: `dst` receives the INDEX of the arm that
    // won, and the winner's RESULT is written back over its own future
    // register. Both halves are what `compile_select`
    // (verum_vbc/src/codegen/expressions.rs) already assumes:
    //
    //     self.ctx.emit(Instruction::Select { dst: index_reg, … });
    //     … CmpI { op: Eq, a: index_reg, b: <literal i> }   // index
    //     … compile_pattern_bind(pattern, future_regs[i])   // result
    //
    // Before this, the handler wrote the RESULT VALUE into `dst`. The
    // emitted code then compared a result against 0, 1, 2 … , no arm
    // ever matched, no body ran, and the select's destination register
    // kept whatever it happened to hold — measured as `()`, as a raw
    // `0x7ffd…` TypeRef tag, and as a select STATEMENT whose arms
    // printed nothing at all. The two sides had different ideas of what
    // one register meant, and nothing checked.
    let retry_pc = state.pc() - 1;
    let dst = read_reg(state)?;
    // T1131, SECOND HALF — READ THE OPERAND THE SHAPE IT WAS WRITTEN.
    //
    // The encoder writes a register VECTOR (bytecode.rs,
    // `Instruction::Select` -> `encode_reg_vec`):
    //     varint(count), then `count` registers
    // This handler called `read_reg_range`, which reads
    //     one register, then ONE BYTE as a count
    // — a different wire shape entirely, so the stream desynchronised
    // at the operand's first byte and everything after it, including
    // the next instruction, was decoded from the wrong offset.
    // Measured: `Invalid bytecode at pc 36: invalid TypeRef tag 64 in
    // stream` on a program that never executed a line.
    //
    // The registers are NOT necessarily consecutive — `compile_select`
    // compiles each arm's future with `compile_expr`, which allocates
    // from a free list — so a range could not have represented them
    // even if the count had been read correctly.
    let future_count = read_varint(state)? as usize;
    let mut future_regs: Vec<Reg> = Vec::with_capacity(future_count.min(64));
    for _ in 0..future_count {
        future_regs.push(read_reg(state)?);
    }
    // CONSUME THE HANDLER TABLE.
    //
    // The encoder writes it (bytecode.rs, `Instruction::Select`):
    //     encode_reg(dst); encode_reg_vec(futures);
    //     encode_varint(handlers.len()); handlers.map(encode_signed_varint)
    // and the decoder reads it back symmetrically. This HANDLER read
    // only the first two, so the program counter was left standing in
    // the middle of its own instruction and the next byte was decoded
    // as an opcode. Measured: a `select` racing `token.cancelled()`
    // died before running with
    //     Invalid bytecode at pc 36: invalid TypeRef tag 64 in stream
    // — a program that never executed a line, blamed on a type tag.
    //
    // The offsets are not used at dispatch (the emitter follows the
    // Select with its own compare-and-jump ladder), but they are in the
    // stream and must be walked past. Reading a field you will not use
    // is not waste here; it is the definition of the instruction's
    // length.
    let handler_count = read_varint(state)? as usize;
    for _ in 0..handler_count {
        let _offset = read_signed_varint(state)?;
    }

    if future_regs.is_empty() {
        // No arms: no index can be right. -1 matches no `CmpI` the
        // codegen emits, so every arm is skipped and the select's value
        // stays whatever the emitter initialised — which is the only
        // honest answer to "which of nothing won".
        state.set_reg(dst, Value::from_i64(-1));
        return Ok(DispatchResult::Continue);
    }

    // Collect task IDs from the future registers
    let mut task_entries: Vec<(Option<TaskId>, usize)> = Vec::new();
    for (i, reg) in future_regs.iter().enumerate() {
        let val = state.get_reg(*reg);
        let tid = if val.is_int() {
            decode_task_id(val.as_i64())
        } else {
            None
        };
        task_entries.push((tid, i));
    }

    if task_entries.iter().any(|(id, _)| id.is_some()) {
        loop {
            for &(id, index) in &task_entries {
                if let Some(id) = id && let Some(task) = state.tasks.get(id)
                    && let Some(value) = task.outcome()? {
                    state.set_reg(future_regs[index], value);
                    state.set_reg(dst, Value::from_i64(index as i64));
                    return Ok(DispatchResult::Continue);
                }
            }
            // Every arm is polled on the next visit. The oldest runnable takes
            // a single turn, so an indefinitely pending first arm cannot hide a ready sibling.
            if state.task_may_suspend {
                state.set_pc(retry_pc);
                state.turn_yielded = true;
                return Ok(DispatchResult::Continue);
            }
            let Some(next) = state.tasks.steal_ready() else {
                let missing = task_entries.iter().find_map(|&(id, _)| id).expect("has a task arm");
                return Err(InterpreterError::TaskFailed { task_id: missing });
            };
            if let Err(error @ InterpreterError::InstructionLimitExceeded { .. }) = super::super::task_turn::run_one_turn(state, next) { return Err(error); }
            state.blocking_pools.check_dispatch()?;
        }
    }

    // Nothing resolved to a task. The first arm is still the one the
    // emitted code will take, and its register already holds whatever
    // the arm expression produced — a non-task value selects itself
    // rather than nothing. Index 0 makes that explicit instead of
    // leaving the destination unwritten.
    state.set_reg(dst, Value::from_i64(0));

    Ok(DispatchResult::Continue)
}

/// Join (0xA4) - Wait for all tasks to complete.
pub(in super::super) fn handle_join(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let retry_pc = state.pc() - 1;
    let dst = read_reg(state)?;
    let tasks = read_reg_range(state)?;

    // Collect decoded task IDs
    let mut task_entries: Vec<Option<TaskId>> = Vec::new();
    for i in 0..tasks.count {
        let reg = Reg(tasks.start.0 + i as u16);
        let val = state.get_reg(reg);
        let tid = if val.is_int() {
            decode_task_id(val.as_i64())
        } else {
            None
        };
        task_entries.push(tid);
    }

    let mut results = Vec::with_capacity(tasks.count as usize);
    for (index, id) in task_entries.into_iter().enumerate() {
        if let Some(id) = id {
            let Some(result) = super::super::task_turn::task_result(state, id, retry_pc)? else {
                return Ok(DispatchResult::Continue);
            };
            results.push(result);
        } else {
            results.push(state.get_reg(Reg(tasks.start.0 + index as u16)));
        }
    }

    let list_val = alloc_list_from_values(state, results)?;
    state.set_reg(dst, list_val);

    Ok(DispatchResult::Continue)
}

/// FutureReady (0xA5) - Check if a future is ready (non-blocking).
pub(in super::super) fn handle_future_ready(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let future_reg = read_reg(state)?;
    let val = state.get_reg(future_reg);

    let is_ready = if val.is_int() {
        if let Some(task_id) = decode_task_id(val.as_i64()) {
            state
                .tasks
                .get(task_id)
                .map(|t| t.status == TaskStatus::Completed || t.status == TaskStatus::Failed)
                .unwrap_or(true)
        } else {
            true
        }
    } else {
        true
    };

    state.set_reg(dst, Value::from_bool(is_ready));
    Ok(DispatchResult::Continue)
}

/// FutureGet (0xA6) - Get future result (blocking).
pub(in super::super) fn handle_future_get(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let future_reg = read_reg(state)?;
    let value = state.get_reg(future_reg);

    if value.is_int()
        && let Some(task_id) = decode_task_id(value.as_i64())
    {
        // If completed, return result directly
        if let Some(task) = state.tasks.get(task_id)
            && let Some(result) = task.outcome()?
        {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }

        // If pending, execute it
        if state
            .tasks
            .get(task_id)
            .map(|t| t.status == TaskStatus::Pending)
            .unwrap_or(false)
        {
            execute_pending_task(state, task_id)?;
            if let Some(task) = state.tasks.get(task_id)
                && let Some(result) = task.outcome()?
            {
                state.set_reg(dst, result);
                return Ok(DispatchResult::Continue);
            }
        }
    }

    // Not a task handle -- direct value pass-through
    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// AsyncNext (0xA7) - Get next from async iterator.
pub(in super::super) fn handle_async_next(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    use super::super::super::state::GeneratorStatus;

    let dst = read_reg(state)?;
    let iter_reg = read_reg(state)?;
    let iter_value = state.get_reg(iter_reg);

    // Check if iterator is a generator
    if iter_value.is_generator() {
        let gen_id = GeneratorId(iter_value.as_generator_id());

        if !state
            .generators
            .get(gen_id)
            .map(|g| g.can_resume())
            .unwrap_or(false)
        {
            state.set_reg(dst, Value::nil());
            return Ok(DispatchResult::Continue);
        }

        let (func_id, status, reg_count) = {
            let generator =
                state
                    .generators
                    .get(gen_id)
                    .ok_or(InterpreterError::InvalidGeneratorId {
                        generator_id: gen_id,
                    })?;
            (generator.func_id, generator.status, generator.reg_count)
        };

        let (resume_pc, restore_registers, restore_contexts) =
            match status {
                GeneratorStatus::Created => {
                    let generator = state.generators.get(gen_id).ok_or(
                        InterpreterError::InvalidGeneratorId {
                            generator_id: gen_id,
                        },
                    )?;
                    (0u32, generator.saved_registers.clone(), Vec::new())
                }
                GeneratorStatus::Yielded => {
                    let generator = state.generators.get(gen_id).ok_or(
                        InterpreterError::InvalidGeneratorId {
                            generator_id: gen_id,
                        },
                    )?;
                    (
                        generator.saved_pc,
                        generator.saved_registers.clone(),
                        generator.saved_contexts.clone(),
                    )
                }
                _ => {
                    state.set_reg(dst, Value::nil());
                    return Ok(DispatchResult::Continue);
                }
            };

        // Mark as Running
        if let Some(g) = state.generators.get_mut(gen_id) {
            g.status = GeneratorStatus::Running;
        }

        let entry_depth = state.call_stack.depth();
        let return_pc = state.pc();
        state
            .call_stack
            .push_frame(func_id, reg_count, return_pc, dst)?;
        state.registers.push_frame(reg_count);

        let new_reg_base = state.reg_base();
        for (i, val) in restore_registers.iter().enumerate() {
            state.registers.set(new_reg_base, Reg(i as u16), *val);
        }
        if !restore_contexts.is_empty() {
            state.context_stack.restore_entries(restore_contexts);
        }

        state.current_generator = Some(gen_id);
        state.set_pc(resume_pc);

        // Run generator until yield or completion
        let _result = dispatch_loop_table_with_entry_depth(state, entry_depth);

        // Check result
        if let Some(gen_ref) = state.generators.get(gen_id) {
            if gen_ref.status == GeneratorStatus::Yielded {
                if let Some(val) = gen_ref.yielded_value {
                    state.set_reg(dst, val);
                } else {
                    state.set_reg(dst, Value::nil());
                }
            } else {
                state.set_reg(dst, Value::nil());
            }
        } else {
            state.set_reg(dst, Value::nil());
        }
    } else {
        state.set_reg(dst, Value::nil());
    }

    Ok(DispatchResult::Continue)
}

// ============================================================================
// Nursery Operations
// ============================================================================

/// NurseryInit (0xA8) - Initialize a new nursery scope.
pub(in super::super) fn handle_nursery_init(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Honour the `[runtime].nurseries` feature gate from verum.toml.
    // The nursery surface (init/spawn/await/cancel/config/error)
    // gates at construction so a single rejection covers every
    // nursery operation downstream — without a nursery handle the
    // other ops are unreachable. Before this gate the
    // `nurseries_enabled` config field was inert.
    if !state.config.nurseries_enabled {
        return Err(InterpreterError::Panic {
            message: "nurseries disabled by [runtime].nurseries = false in verum.toml — \
                 nursery construction is unavailable in this build"
                .to_string(),
        });
    }
    let dst = read_reg(state)?;
    let nursery_id = state.nurseries.create();
    state.set_reg(dst, Value::from_i64(nursery_id as i64));
    Ok(DispatchResult::Continue)
}

/// NurserySpawn (0xA9) - Spawn a task into nursery (deferred execution).
pub(in super::super) fn handle_nursery_spawn(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let nursery_reg = read_reg(state)?;
    let task_reg = read_reg(state)?;

    let task_val = state.get_reg(task_reg);
    let nursery_id = checked_nursery_id(state, nursery_reg)?;

    require_open_nursery(state, nursery_id)?;
    let (id, function) = if let Some(id) = task_val.try_as_i64().and_then(decode_task_id) {
        let task = state.tasks.get(id).ok_or(InterpreterError::TaskFailed { task_id: id })?;
        if task.nursery.is_some_and(|owner| owner != nursery_id) {
            return Err(InterpreterError::InvalidOperand { message: "task already belongs to a different nursery".into() });
        }
        (id, task.func_id)
    } else {
        let (function, _) = super::super::synchronous_callable(state, task_val)?;
        let contexts = state.context_stack.clone_entries();
        (state.tasks.spawn_closure_deferred_with_contexts(task_val, contexts), function)
    };
    state.tasks.get_mut(id).expect("registered task").nursery.get_or_insert(nursery_id);
    let nursery = state.nurseries.get_mut(nursery_id).expect("checked nursery");
    let child = match nursery.tasks.iter().find(|child| child.scheduled == Some(id)) {
        Some(child) => child.task_id,
        None => nursery.attach_task(id, function),
    };
    state.set_reg(dst, Value::from_i64(child as i64));
    Ok(DispatchResult::Continue)
}

/// NurseryAwait (0xAA) - Wait for all nursery tasks to complete.
pub(in super::super) fn handle_nursery_await(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let retry_pc = state.pc() - 1;
    let success_reg = read_reg(state)?;
    let nursery_reg = read_reg(state)?;

    let nursery_id = checked_nursery_id(state, nursery_reg)?;
    if state.current_exception.is_some() && state.call_stack.current_frame_nursery() != Some(nursery_id) {
        return Err(InterpreterError::InvalidBytecode {
            pc: retry_pc as usize, message: "exception cleanup must join the nursery entered by this frame".into(),
        });
    }

    let nursery = state.nurseries.get_mut(nursery_id).expect("checked nursery");
    if nursery.status == NurseryStatus::Completed {
        let success = nursery.accumulated_error.is_none() && !nursery.has_error();
        state.set_reg(success_reg, Value::from_bool(success));
        return Ok(DispatchResult::Continue);
    }
    nursery.status = NurseryStatus::Awaiting;
    loop {
        let nursery = state.nurseries.get_mut(nursery_id).expect("checked nursery");
        let index = nursery.next_to_join;
        let Some(child) = nursery.tasks.get_mut(index) else { break; };
        if child.status != TaskStatus::Pending {
            nursery.next_to_join += 1;
            continue;
        }
        let id = *child.scheduled.get_or_insert_with(|| {
            let contexts = state.context_stack.clone_entries();
            match child.closure_val.take() {
                Some(closure) => state.tasks.spawn_closure_deferred_with_contexts(closure, contexts),
                None => state.tasks.spawn_deferred_with_contexts(child.func_id, Default::default(), contexts),
            }
        });
        state.tasks.get_mut(id).expect("scheduled child").nursery.get_or_insert(nursery_id);
        let (status, result, error) = match super::super::task_turn::task_result(state, id, retry_pc) {
            Ok(Some(value)) => (TaskStatus::Completed, Some(value), None),
            Ok(None) => return Ok(DispatchResult::Continue),
            Err(error) if super::panic_runtime::panic_class_message(&error).is_some()
                || matches!(error, InterpreterError::TaskFailed { .. }) => {
                if observe_deadline(state, nursery_id).is_some() {
                    (TaskStatus::Failed, None, None)
                } else {
                    let thrown = state.tasks.get_mut(id).and_then(|task| task.thrown_value.take());
                    let value = nursery_failure(state, thrown, error)?;
                    (TaskStatus::Failed, None, Some(value))
                }
            }
            Err(error) => return Err(error),
        };
        let nursery = state.nurseries.get_mut(nursery_id).expect("checked nursery");
        let child = &mut nursery.tasks[index];
        child.status = status;
        child.result = result;
        child.error = error;
        nursery.next_to_join += 1;
        if nursery.accumulated_error.is_none() {
            nursery.accumulated_error = error;
        }
    }
    let expired = observe_deadline(state, nursery_id);
    let error = expired.map(|counts| timeout_error(state, counts)).transpose()?;
    let nursery = state.nurseries.get_mut(nursery_id).expect("checked nursery");
    nursery.status = NurseryStatus::Completed;
    if let Some(error) = error { nursery.accumulated_error = Some(error); }
    let success = nursery.accumulated_error.is_none() && !nursery.has_error();
    state.set_reg(success_reg, Value::from_bool(success));

    Ok(DispatchResult::Continue)
}

/// NurseryCancel (0xAB) - Cancel all tasks in nursery.
pub(in super::super) fn handle_nursery_cancel(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let nursery_reg = read_reg(state)?;

    let nursery_id = checked_nursery_id(state, nursery_reg)?;

    // Mark all pending tasks as cancelled with a descriptive error so the
    // parent nursery can distinguish cancellation from silent nil failures.
    let cancel_err = alloc_string_value(state, "nursery cancelled")?;
    if let Some(nursery) = state.nurseries.get_mut(nursery_id) {
        for task in &mut nursery.tasks {
            if task.status == TaskStatus::Pending {
                task.status = TaskStatus::Failed;
                task.error = Some(cancel_err);
            }
        }
    }

    Ok(DispatchResult::Continue)
}

fn checked_nursery_id(state: &InterpreterState, reg: Reg) -> InterpreterResult<u64> {
    state.get_reg(reg).try_as_i64()
        .and_then(|id| u64::try_from(id).ok())
        .filter(|id| state.nurseries.get(*id).is_some())
        .ok_or_else(|| InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "expected a live nursery handle".into(),
        })
}

fn current_nursery(state: &InterpreterState) -> Option<u64> {
    state.call_stack.current_nursery().or_else(||
        state.executing_task.and_then(|id| state.tasks.get(id)).and_then(|task| task.nursery))
}

fn require_open_nursery(state: &InterpreterState, id: u64) -> InterpreterResult<()> {
    if state.nurseries.get(id).is_some_and(|scope| matches!(scope.status, NurseryStatus::Active | NurseryStatus::Awaiting)) {
        return Ok(());
    }
    Err(InterpreterError::Panic { message: "cannot spawn into a closed nursery".into() })
}

/// Check only at an ordinary suspension point. When unwinding, the active
/// exception retains its ticket while its lexical children are joined.
fn check_child_deadline(state: &mut InterpreterState) -> InterpreterResult<Option<TaskId>> {
    let Some(id) = state.executing_task else { return Ok(None); };
    if !state.task_may_suspend || state.current_exception.is_some()
        || state.tasks.get(id).is_none_or(|task| task.nursery_deadline_state == NurseryDeadlineState::Delivered) {
        return Ok(None);
    }
    let Some(nursery) = current_nursery(state)
        .filter(|id| state.nurseries.get(*id).is_some_and(|scope| scope.deadline.is_some()))
    else { return Ok(None); };
    if observe_deadline(state, nursery).is_some() {
        state.tasks.get_mut(id).expect("running child").nursery_deadline_state = NurseryDeadlineState::Delivered;
        return Err(InterpreterError::Panic { message: "nursery deadline expired".into() });
    }
    Ok(Some(id))
}

pub(in super::super) fn resume_after_yield(state: &mut InterpreterState, id: TaskId) -> InterpreterResult<()> {
    let task = state.tasks.get_mut(id).expect("resumed child");
    if task.nursery_deadline_state == NurseryDeadlineState::Yielded {
        task.nursery_deadline_state = NurseryDeadlineState::Running;
        check_child_deadline(state)?;
    }
    Ok(())
}

pub(in super::super) fn observe_deadline(state: &mut InterpreterState, nursery: u64) -> Option<(usize, usize)> {
    let (deadline, owner) = state.nurseries.get(nursery)?.deadline?;
    if std::time::Instant::now() < deadline { return None; }
    let scope = state.nurseries.get(owner)?;
    if let Some(counts) = scope.timeout_counts { return Some(counts); }
    let mut counts = (0, 0);
    for child in &scope.tasks {
        let status = child.scheduled.and_then(|id| state.tasks.get(id)).map(|task| task.status);
        match status.unwrap_or(child.status) {
            TaskStatus::Completed => counts.1 += 1,
            TaskStatus::Failed => {}
            _ => counts.0 += 1,
        }
    }
    state.nurseries.get_mut(owner)?.timeout_counts = Some(counts);
    Some(counts)
}

fn timeout_error(state: &mut InterpreterState, (pending, completed): (usize, usize)) -> InterpreterResult<Value> {
    const ERROR: &str = "core.async.nursery.NurseryError";
    let variant = state.type_name_index.get(ERROR).and_then(|id| state.module.get_type(*id))
        .and_then(|ty| ty.variants.iter().find(|variant| state.module.get_string(variant.name) == Some("Timeout")));
    let Some(variant) = variant.filter(|v| v.kind == crate::types::VariantKind::Record && v.fields.len() == 2) else {
        return Err(InterpreterError::Panic { message: format!("nursery timed out with {pending} pending and {completed} completed") });
    };
    let fields = variant.fields.as_slice();
    let names = (state.module.get_string(fields[0].name), state.module.get_string(fields[1].name));
    let counts = match names {
        (Some("pending_count"), Some("completed_count")) => [pending, completed],
        (Some("completed_count"), Some("pending_count")) => [completed, pending],
        _ => return Err(InterpreterError::InvalidOperand { message: "invalid NurseryError.Timeout count fields".into() }),
    };
    if fields.iter().any(|field| field.type_ref != crate::TypeRef::Concrete(crate::TypeId::INT)) {
        return Err(InterpreterError::InvalidOperand { message: "NurseryError.Timeout counts must be Int".into() });
    }
    let values = counts.map(|count| Value::from_i64(count as i64));
    super::heap_helpers::wrap_in_variant(state, ERROR, variant.tag, &values)
}

/// A recover parameter is the declared NurseryError. A task may also terminate with
/// an unhandled throw or a VM panic; preserve that diagnostic inside its Panic variant.
fn nursery_failure(
    state: &mut InterpreterState,
    thrown: Option<Value>,
    cause: InterpreterError,
) -> InterpreterResult<Value> {
    let Some(error_type) = state.type_name_index.get("core.async.nursery.NurseryError").copied() else {
        return Err(cause);
    };
    if let Some(value) = thrown.filter(Value::is_regular_ptr) {
        let payload = value.as_ptr::<u8>().wrapping_add(crate::interpreter::heap::OBJECT_HEADER_SIZE);
        if state.heap.get_object(payload).is_some_and(|object| object.type_id() == error_type) {
            return Ok(value);
        }
    }
    let tag = state.module.get_type(error_type).and_then(|descriptor| {
        descriptor.variants.iter().find(|variant| {
            state.module.get_string(variant.name) == Some("Panic") && variant.arity == 1
        }).map(|variant| variant.tag)
    });
    let Some(tag) = tag else { return Err(cause); };
    let message = match super::panic_runtime::panic_class_message(&cause) {
        Some(message) => alloc_string_value(state, message)?,
        None => alloc_string_value(state, &cause.to_string())?,
    };
    super::method_dispatch::alloc_variant_with_payload(state, error_type, tag, message)
}

/// NurseryConfig (0xAC) carries the option between the nursery and value registers.
pub(in super::super) fn handle_nursery_config(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let nursery_reg = read_reg(state)?;
    let option = read_varint(state)?;
    let value = read_reg(state)?;
    let nursery = checked_nursery_id(state, nursery_reg)?;
    let argument = match option {
        0..=2 => state.get_reg(value).try_as_i64()
            .and_then(|value| u64::try_from(value).ok())
            .filter(|value| option != 2 || *value <= 2)
            .ok_or_else(|| InterpreterError::InvalidBytecode {
                pc: state.pc() as usize, message: "invalid nursery option value".into(),
            })?,
        3 | 4 => 0,
        _ => return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "unknown nursery option".into(),
        }),
    };
    match option {
        0 => {
            let deadline = std::time::Instant::now().checked_add(std::time::Duration::from_millis(argument))
                .ok_or_else(|| InterpreterError::InvalidOperand { message: "nursery deadline outside the monotonic clock range".into() })?;
            state.nurseries.configure(nursery, 0, argument);
            state.nurseries.get_mut(nursery).expect("checked nursery").deadline = Some((deadline, nursery));
        }
        3 => {
            let parent = current_nursery(state).and_then(|id| state.nurseries.get(id)).and_then(|scope| scope.deadline);
            let scope = state.nurseries.get_mut(nursery).expect("checked nursery");
            if let Some(parent) = parent && scope.deadline.is_none_or(|(at, _)| parent.0 < at) {
                scope.deadline = Some(parent);
            }
            state.call_stack.enter_nursery(nursery);
        }
        4 if !state.call_stack.exit_nursery(nursery) => return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize, message: "nursery exit does not match the entered scope".into(),
        }),
        4 => {}
        _ => state.nurseries.configure(nursery, option as u8, argument),
    }
    Ok(DispatchResult::Continue)
}

/// NurseryError (0xAD) - Get nursery error (if any task failed).
pub(in super::super) fn handle_nursery_error(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let nursery_reg = read_reg(state)?;

    let nursery_id = checked_nursery_id(state, nursery_reg)?;

    let error = state.nurseries.get_error(nursery_id).unwrap_or(Value::nil());
    state.set_reg(dst, error);
    Ok(DispatchResult::Continue)
}

// ============================================================================
// T-DEFER-ASYNC-FN-SM V0 — handle_async_yield tests
// ============================================================================

#[cfg(test)]
mod async_yield_tests {
    use super::*;
    use crate::FunctionId;
    use crate::interpreter::state::{InterpreterState, TaskStatus};
    use crate::module::VbcModule;
    use std::sync::Arc;

    /// Empty task queue → `handle_async_yield` is a no-op,
    /// `coop_pump_depth` stays 0, returns Continue.
    #[test]
    fn yield_with_empty_queue_is_noop() {
        let module = Arc::new(VbcModule::new("yield_test".to_string()));
        let mut state = InterpreterState::new(module);
        assert_eq!(state.coop_pump_depth, 0);
        assert!(state.tasks.is_empty());

        let r = handle_async_yield(&mut state).expect("yield ok");
        assert!(matches!(r, DispatchResult::Continue));
        assert_eq!(state.coop_pump_depth, 0);
    }

    /// One pending sibling task → `handle_async_yield` pumps it
    /// (status flips from Pending to Failed since FunctionId(0)
    /// doesn't exist in the empty module). Pump-depth back to 0
    /// after.
    #[test]
    fn yield_pumps_one_pending_sibling() {
        let module = Arc::new(VbcModule::new("yield_pump_test".to_string()));
        let mut state = InterpreterState::new(module);
        let task_id = state.tasks.spawn(FunctionId(0));
        assert!(state.tasks.has_pending());
        let pre_status = state.tasks.get(task_id).map(|t| t.status);
        assert_eq!(pre_status, Some(TaskStatus::Pending));

        let r = handle_async_yield(&mut state).expect("yield ok");
        assert!(matches!(r, DispatchResult::Continue));

        let post_status = state.tasks.get(task_id).map(|t| t.status);
        assert!(
            !matches!(post_status, Some(TaskStatus::Pending)),
            "task should have been pumped (got {post_status:?})",
        );
        assert_eq!(state.coop_pump_depth, 0);
    }

    /// At-cap pump depth → `handle_async_yield` degenerates to
    /// no-op (preserves correctness, prevents stack overflow under
    /// pathological many-task `.await` chains). Sibling stays
    /// pending.
    #[test]
    fn yield_at_max_depth_is_noop() {
        use crate::interpreter::dispatch_table::handlers::net_runtime::MAX_COOP_PUMP_DEPTH;

        let module = Arc::new(VbcModule::new("yield_cap_test".to_string()));
        let mut state = InterpreterState::new(module);
        let task_id = state.tasks.spawn(FunctionId(0));
        state.coop_pump_depth = MAX_COOP_PUMP_DEPTH;

        let r = handle_async_yield(&mut state).expect("yield ok");
        assert!(matches!(r, DispatchResult::Continue));

        // Cap unchanged; sibling still pending (no pump happened).
        assert_eq!(state.coop_pump_depth, MAX_COOP_PUMP_DEPTH);
        let status = state.tasks.get(task_id).map(|t| t.status);
        assert_eq!(status, Some(TaskStatus::Pending));
    }
}
