//! Async and nursery operation handlers for VBC interpreter dispatch.
//!
//! Handles: Spawn (0xA0), Await (0xA1), Select (0xA3), Join (0xA4),
//! FutureReady (0xA5), FutureGet (0xA6), AsyncNext (0xA7),
//! NurseryInit (0xA8), NurserySpawn (0xA9), NurseryAwait (0xAA),
//! NurseryCancel (0xAB), NurseryConfig (0xAC), NurseryError (0xAD)

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::{GeneratorId, InterpreterState, TaskId, TaskStatus};
use super::super::DispatchResult;
use super::super::{
    alloc_list_from_values, call_closure_sync, dispatch_loop_table_with_entry_depth,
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

    state.set_reg(dst, Value::from_i64(encode_task_id(task_id)));

    Ok(DispatchResult::Continue)
}

/// AsyncYield (0xAE) — cooperative yield-point at `.await`
/// (T-DEFER-ASYNC-FN-SM V0).
///
/// Pumps one ready sibling task off the FIFO end of the task
/// queue (via the existing `pump_one_ready_task` machinery from
/// VBC-COOP-SCHED-1) before continuing execution. Bounded by
/// `MAX_COOP_PUMP_DEPTH` to prevent stack overflow under
/// pathological many-task graphs (deep `.await` chains pumping
/// other tasks that themselves `.await` etc.).
///
/// **Semantics**: this is NOT a true coroutine suspend. The
/// current task does NOT yield its OS-thread slot — it pumps
/// ONE sibling end-to-end via `execute_pending_task`, then
/// resumes the dispatch loop. This is the cooperative-
/// scheduling equivalent of "give someone else a turn between
/// awaits" rather than "park yourself until ready". Full
/// state-machine lowering (V2) will give true suspend; this V0
/// closes the starvation gap that blocked async-fn use today.
///
/// No-operand opcode — pure side-effect on the scheduler.
pub(in super::super) fn handle_async_yield(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    use super::net_runtime::{pump_one_ready_task, MAX_COOP_PUMP_DEPTH};
    if state.coop_pump_depth < MAX_COOP_PUMP_DEPTH {
        state.coop_pump_depth += 1;
        let _ = pump_one_ready_task(state);
        state.coop_pump_depth -= 1;
    }
    // At-cap → degenerate to no-op. Correctness preserved; the
    // current task continues without pumping a sibling. Same
    // degradation strategy as `io_wait_readable_coop`.
    Ok(DispatchResult::Continue)
}

/// Await (0xA1) - Await an async task.
pub(in super::super) fn handle_await(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let task_reg = read_reg(state)?;

    let task_val = state.get_reg(task_reg);

    // Check if the value is a task handle (sentinel-encoded from Spawn)
    if task_val.is_int()
        && let Some(task_id) = decode_task_id(task_val.as_i64())
    {
        // If the task is already completed, return its result immediately
        if let Some(task) = state.tasks.get(task_id)
            && let Some(result) = task.outcome()?
        {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }

        // Task is pending -- execute it now (cooperative scheduling)
        execute_pending_task(state, task_id)?;

        // Retrieve the result
        if let Some(task) = state.tasks.get(task_id)
            && let Some(result) = task.outcome()?
        {
            state.set_reg(dst, result);
            return Ok(DispatchResult::Continue);
        }
    }

    // Not a task handle -- value is a direct result
    state.set_reg(dst, task_val);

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

    // Check if any task is already completed
    for &(tid_opt, idx) in &task_entries {
        if let Some(tid) = tid_opt
            && let Some(task) = state.tasks.get(tid)
            && let Some(result) = task.outcome()?
        {
            // Result over the winner's own future register, index in dst.
            state.set_reg(future_regs[idx], result);
            state.set_reg(dst, Value::from_i64(idx as i64));
            return Ok(DispatchResult::Continue);
        }
    }

    // Execute pending tasks until one of our targets completes
    for &(tid_opt, idx) in &task_entries {
        if let Some(tid) = tid_opt
            && state
                .tasks
                .get(tid)
                .map(|t| t.status == TaskStatus::Pending)
                .unwrap_or(false)
        {
            execute_pending_task(state, tid)?;
            if let Some(task) = state.tasks.get(tid)
                && let Some(result) = task.outcome()?
            {
                state.set_reg(future_regs[idx], result);
                state.set_reg(dst, Value::from_i64(idx as i64));
                return Ok(DispatchResult::Continue);
            }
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

    // Execute all pending tasks
    for &tid_opt in &task_entries {
        if let Some(tid) = tid_opt
            && state
                .tasks
                .get(tid)
                .map(|t| t.status == TaskStatus::Pending)
                .unwrap_or(false)
        {
            execute_pending_task(state, tid)?;
        }
    }

    // Collect results
    let mut results = Vec::with_capacity(tasks.count as usize);
    for (i, &tid_opt) in task_entries.iter().enumerate() {
        if let Some(tid) = tid_opt
            && let Some(task) = state.tasks.get(tid)
            && let Some(result) = task.outcome()?
        {
            results.push(result);
            continue;
        }
        // Fallback: use register value directly
        let reg = Reg(tasks.start.0 + i as u16);
        results.push(state.get_reg(reg));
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
    let nursery_reg = read_reg(state)?;
    let task_reg = read_reg(state)?;

    let nursery_val = state.get_reg(nursery_reg);
    let task_val = state.get_reg(task_reg);
    let nursery_id = nursery_val.as_i64() as u64;

    if task_val.is_ptr() && !task_val.is_nil() {
        // Closure -- register for deferred execution
        if let Some(nursery) = state.nurseries.get_mut(nursery_id) {
            nursery.spawn_closure(task_val);
        }
    } else if task_val.is_int() {
        // Task ID from a previous Spawn -- link to this nursery
        let task_id = TaskId(task_val.as_i64() as u64);
        if let Some(task) = state.tasks.get(task_id) {
            let func_id = task.func_id;
            let result = task.result;
            let status = task.status;
            state.nurseries.spawn_task(nursery_id, func_id);
            if let Some(nursery) = state.nurseries.get_mut(nursery_id)
                && let Some(ntask) = nursery.tasks.last_mut()
            {
                ntask.status = status;
                ntask.result = result;
            }
        }
    }

    Ok(DispatchResult::Continue)
}

/// NurseryAwait (0xAA) - Wait for all nursery tasks to complete.
pub(in super::super) fn handle_nursery_await(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let nursery_reg = read_reg(state)?;
    let success_reg = read_reg(state)?;

    let nursery_val = state.get_reg(nursery_reg);
    let nursery_id = nursery_val.as_i64() as u64;

    // Collect pending closures from the nursery before executing
    let pending_closures: Vec<(usize, Value)> =
        if let Some(nursery) = state.nurseries.get(nursery_id) {
            nursery
                .tasks
                .iter()
                .enumerate()
                .filter(|(_, t)| t.status == TaskStatus::Pending && t.closure_val.is_some())
                .filter_map(|(i, t)| t.closure_val.map(|v| (i, v)))
                .collect()
        } else {
            Vec::new()
        };

    // Execute each pending closure
    for (task_idx, closure_val) in pending_closures {
        match call_closure_sync(state, closure_val, &[]) {
            Ok(result) => {
                if let Some(nursery) = state.nurseries.get_mut(nursery_id)
                    && let Some(task) = nursery.tasks.get_mut(task_idx)
                {
                    task.status = TaskStatus::Completed;
                    task.result = Some(result);
                }
            }
            Err(e) => {
                // Preserve error message instead of dropping it silently.
                // Store the formatted error as a Verum string value in both
                // task.error and nursery.accumulated_error for downstream inspection.
                let err_str = format!("{}", e);
                let err_value = alloc_string_value(state, &err_str).unwrap_or(Value::nil());
                if let Some(nursery) = state.nurseries.get_mut(nursery_id) {
                    if let Some(task) = nursery.tasks.get_mut(task_idx) {
                        task.status = TaskStatus::Failed;
                        task.error = Some(err_value);
                    }
                    nursery.accumulated_error = Some(err_value);
                }
            }
        }
    }

    // Also execute any tasks that were linked from Spawn (not closures)
    let linked_task_ids: Vec<(usize, FunctionId)> =
        if let Some(nursery) = state.nurseries.get(nursery_id) {
            nursery
                .tasks
                .iter()
                .enumerate()
                .filter(|(_, t)| t.status == TaskStatus::Pending && t.closure_val.is_none())
                .map(|(i, t)| (i, t.func_id))
                .collect()
        } else {
            Vec::new()
        };

    for (task_idx, _func_id) in linked_task_ids {
        if let Some(nursery) = state.nurseries.get_mut(nursery_id)
            && let Some(task) = nursery.tasks.get_mut(task_idx)
        {
            task.status = TaskStatus::Completed;
            task.result = Some(Value::unit());
        }
    }

    let all_ok = if let Some(nursery) = state.nurseries.get(nursery_id) {
        !nursery.has_error()
    } else {
        true
    };

    state.set_reg(success_reg, Value::from_bool(all_ok));

    Ok(DispatchResult::Continue)
}

/// NurseryCancel (0xAB) - Cancel all tasks in nursery.
pub(in super::super) fn handle_nursery_cancel(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let nursery_reg = read_reg(state)?;

    let nursery_val = state.get_reg(nursery_reg);
    let nursery_id = nursery_val.as_i64() as u64;

    // Mark all pending tasks as cancelled with a descriptive error so the
    // parent nursery can distinguish cancellation from silent nil failures.
    let cancel_err = alloc_string_value(state, "nursery cancelled").unwrap_or(Value::nil());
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

/// NurseryConfig (0xAC) - Configure nursery options.
pub(in super::super) fn handle_nursery_config(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let nursery_reg = read_reg(state)?;
    let config_reg = read_reg(state)?;

    let nursery_val = state.get_reg(nursery_reg);
    let config_val = state.get_reg(config_reg);
    let nursery_id = nursery_val.as_i64() as u64;
    let config_int = config_val.as_i64();

    if let Some(nursery) = state.nurseries.get_mut(nursery_id) {
        let config_type = (config_int >> 32) & 0xFF;
        let config_value = config_int & 0xFFFFFFFF;
        match config_type {
            0 => nursery.timeout_ms = config_value as u64,
            1 => nursery.max_tasks = config_value as u64,
            _ => {} // Unknown config -- ignore
        }
    }

    Ok(DispatchResult::Continue)
}

/// NurseryError (0xAD) - Get nursery error (if any task failed).
pub(in super::super) fn handle_nursery_error(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let nursery_reg = read_reg(state)?;

    let nursery_val = state.get_reg(nursery_reg);
    let nursery_id = nursery_val.as_i64() as u64;

    if let Some(nursery) = state.nurseries.get(nursery_id) {
        if let Some(err_val) = nursery.accumulated_error {
            state.set_reg(dst, err_val);
        } else {
            state.set_reg(dst, Value::nil());
        }
    } else {
        state.set_reg(dst, Value::nil());
    }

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
