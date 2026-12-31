//! A ready task owns its VBC frames until it completes. A turn returns to the
//! scheduler at a cooperative yield; resumption continues at the saved PC.
use super::super::registers::TaskRegisters;
use super::super::stack::CallStack;
use super::super::state::{
    ContextStack, ExceptionHandlerStack, GeneratorId, PendingException, SpawnCall, TaskId,
    TaskStatus,
};
use super::{InterpreterError, InterpreterResult, InterpreterState, Reg, Value};
use crate::FunctionId;
use crate::interpreter::WitnessTable;

#[derive(Debug, Default)]
pub(in crate::interpreter) struct TaskContinuation {
    registers: TaskRegisters,
    call_stack: CallStack,
    context_stack: ContextStack,
    exception_handlers: ExceptionHandlerStack,
    current_exception: Option<PendingException>,
    pending_call_witness: Option<WitnessTable>,
    pending_deref_receiver: Option<Value>,
    awaiting_task: Option<TaskId>,
    last_generic_eq: Option<(Reg, Value, Value, u32)>,
    cbgr_deref_source: Option<(u16, usize)>,
    cbgr_bypass_depth: u32,
    arg_stack: Vec<Value>,
    defer_stack: Vec<(i64, i64)>,
    pending_drops: Vec<Value>,
    current_generator: Option<GeneratorId>,
    grad_guards: super::super::autodiff_record::RecordingGuards,
    grad_reg_nodes: std::collections::HashMap<u32, (super::super::autodiff::TensorId, u64)>,
    grad_pending_return: Option<(super::super::autodiff::TensorId, u64)>,
    executing_task: Option<TaskId>,
    task_may_suspend: bool,
    turn_yielded: bool,
    waiting_for: Option<TaskId>,
}

impl TaskContinuation {
    fn switch(&mut self, state: &mut InterpreterState) {
        state.registers.switch_task(&mut self.registers);
        macro_rules! exchange {
            ($($field:ident),*) => { $(std::mem::swap(&mut self.$field, &mut state.$field);)* };
        }
        exchange!(
            call_stack,
            context_stack,
            exception_handlers,
            current_exception,
            pending_call_witness,
            pending_deref_receiver,
            awaiting_task,
            last_generic_eq,
            cbgr_deref_source,
            cbgr_bypass_depth,
            arg_stack,
            defer_stack,
            pending_drops,
            current_generator,
            grad_guards, grad_reg_nodes,
            grad_pending_return,
            executing_task,
            task_may_suspend,
            turn_yielded,
            waiting_for
        );
    }

    /// Visit all non-register VM `Value` roots held by a suspended task
    /// continuation (its live register pages are visited via `RegisterFile`) (T6606).
    pub(in crate::interpreter) fn visit_roots(&self, mut f: impl FnMut(Value)) {
        self.context_stack.visit_present_values(&mut f);
        if let Some(exc) = &self.current_exception {
            exc.visit_roots(&mut f);
        }
        if let Some(v) = self.pending_deref_receiver {
            f(v);
        }
        if let Some((_, lhs, rhs, _)) = self.last_generic_eq {
            f(lhs);
            f(rhs);
        }
        for &v in &self.arg_stack {
            f(v);
        }
        for &v in &self.pending_drops {
            f(v);
        }
    }
}

fn begin_task(
    state: &mut InterpreterState,
    function: FunctionId,
    args: &[Value],
    closure: Option<Value>,
    call: SpawnCall,
) -> InterpreterResult<()> {
    let (function, captures, witnesses) = if let Some(value) = closure {
        let (function, count) = super::synchronous_callable(state, value)?;
        let witnesses = state.closure_generic_witnesses(value, function)?;
        (function, count, witnesses)
    } else {
        (function, 0, call.witnesses)
    };
    let descriptor = state
        .module
        .get_function(function)
        .ok_or(InterpreterError::FunctionNotFound(function))?;
    let register_count = descriptor.register_count;
    if closure.is_some() {
        super::check_closure_frame(descriptor, captures, args.len())?;
    } else if args.len() > usize::from(register_count) {
        return Err(InterpreterError::InvalidBytecode {
            pc: 0,
            message: "spawned arguments exceed the task frame".into(),
        });
    }
    let base = state
        .call_stack
        .push_frame(function, register_count, 0, Reg(0))?;
    state
        .registers
        .try_push_frame(register_count)
        .map_err(|depth| InterpreterError::StackOverflow {
            depth,
            max_depth: super::super::registers::MAX_SIZE,
        })?;
    state.tasks.observe_task_entry(&state.module, function);
    if call.parameters_checked {
        state
            .call_stack
            .current_mut()
            .expect("task entry frame")
            .parameter_convention_checked = true;
    }
    if !witnesses.is_empty() {
        state.call_stack.set_generic_witnesses(witnesses);
    }
    if let Some(value) = closure {
        for i in 0..captures {
            // SAFETY: synchronous_callable verified the live allocation and
            // closure_generic_witnesses checked the bounds of its capture prefix.
            let capture = unsafe {
                std::ptr::read(super::super::heap::closure_captures_ptr(value.as_ptr(), i))
            };
            state.registers.set(base, Reg(i as u16), capture);
        }
    }
    for (i, &value) in args.iter().enumerate() {
        state.registers.set(base, Reg((captures + i) as u16), value);
    }
    Ok(())
}

pub(in crate::interpreter) fn run_one_turn(
    state: &mut InterpreterState,
    id: TaskId,
) -> InterpreterResult<()> {
    let (mut activation, entry) = if let Some(activation) = state.task_continuations.remove(&id) {
        state.tasks.get_mut(id).expect("suspended task").status = TaskStatus::Running;
        (activation, None)
    } else {
        let Some((function, args, closure, mut contexts)) = state.tasks.take_task_exec_info(id)
        else {
            return Ok(());
        };
        let call = std::mem::take(&mut state.tasks.get_mut(id).expect("running task").call);
        for entry in &mut contexts {
            entry.stack_depth = 0;
        }
        let mut activation = TaskContinuation {
            call_stack: CallStack::with_max_depth(state.config.max_stack_depth),
            executing_task: Some(id),
            task_may_suspend: true,
            ..Default::default()
        };
        activation.context_stack.restore_entries(contexts);
        (activation, Some((function, args, closure, call)))
    };
    activation.switch(state);
    state.turn_yielded = false;
    state.waiting_for = None;
    let observing = state.tasks.begin_diagnostic_task(Some(id));
    let mut result = (|| {
        if let Some((function, args, closure, call)) = entry {
            begin_task(state, function, &args, closure, call)?;
        } else if let Err(error) = super::handlers::async_nursery::resume_after_yield(state, id)
            && !super::catch_runtime_panic(state, 0, &error)? {
            return Err(error);
        }
        super::dispatch_loop_table_with_entry_depth(state, 0)
    })();
    let suspend = result.is_ok() && state.turn_yielded && !state.call_stack.is_empty();
    if !suspend {
        if let Err(error) = super::handlers::exceptions::discard_unread_panic(state) {
            result = Err(error);
        }
        state.registers.pop_frame(0);
    }
    state.tasks.begin_diagnostic_task(observing);
    activation.switch(state);
    if suspend {
        let waiting_for = activation.waiting_for;
        state.task_continuations.insert(id, activation);
        state.tasks.requeue(id, waiting_for);
        return Ok(());
    }
    if state.blocking_pools.finish_dispatch(id) {
        state.tasks.retire_pool_job(id);
        // A detached callback has no receipt. Surface an uncaught fault at
        // the driving scheduler, including when a socket wait took this turn.
        match result {
            Ok(value) if value.is_unit() => {}
            Ok(_) => state.blocking_pools.report_dispatch_error(InterpreterError::TypeMismatch {
                expected: "Unit", got: "non-unit", operation: "blocking pool dispatch callback",
            }),
            Err(error) => state.blocking_pools.report_dispatch_error(error),
        }
        return Ok(());
    }
    if let Some(scope) = state.tasks.get(id).and_then(|task| task.nursery) {
        super::handlers::async_nursery::observe_deadline(state, scope);
    }
    match result {
        Ok(value) => {
            state.tasks.complete(id, value);
            Ok(())
        }
        Err(error) => {
            state.tasks.fail_with(id, error.clone());
            if let Some(PendingException::Thrown(value)) = activation.current_exception {
                state.tasks.get_mut(id).expect("failed child").thrown_value = Some(value);
            }
            Err(error)
        }
    }
}

/// Awaiting from the host/root can drive the work queue. A VBC task parks at
/// its Await instruction and retries after other ready tasks have progressed.
pub(super) fn task_result(
    state: &mut InterpreterState,
    id: TaskId,
    retry_pc: u32,
) -> InterpreterResult<Option<Value>> {
    if let Some(value) = state
        .tasks
        .get(id)
        .ok_or(InterpreterError::TaskFailed { task_id: id })?
        .outcome()?
    {
        return Ok(Some(value));
    }
    if state.task_may_suspend {
        state.waiting_for = Some(id);
        state.set_pc(retry_pc);
        state.turn_yielded = true;
        return Ok(None);
    }
    wait_for_task(state, id).map(Some)
}

pub(super) fn wait_for_task(state: &mut InterpreterState, id: TaskId) -> InterpreterResult<Value> {
    loop {
        if let Some(value) = state
            .tasks
            .get(id)
            .ok_or(InterpreterError::TaskFailed { task_id: id })?
            .outcome()?
        {
            return Ok(value);
        }
        let next = state
            .tasks
            .steal_ready()
            .ok_or(InterpreterError::TaskFailed { task_id: id })?;
        // Sibling failures remain on their own task until an observer awaits them.
        if let Err(error) = run_one_turn(state, next)
            && (next == id || matches!(error, InterpreterError::InstructionLimitExceeded { .. }))
        {
            return Err(error);
        }
        state.blocking_pools.check_dispatch()?;
    }
}
