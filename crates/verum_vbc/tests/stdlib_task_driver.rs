//! Poll the stdlib's executor state before and after serializing its bytecode.
#![cfg(feature = "codegen")]

use verum_ast::{ItemKind, Module, TypeKind, decl::ImplKind};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
};

fn declarations(source: &str, names: &[&str], inherent: &[&str]) -> Module {
    let mut module = Parser::new(source).parse_module().unwrap();
    module.items.retain(|item| match &item.kind {
        ItemKind::Module(decl) => decl.items.is_none(),
        ItemKind::Type(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Protocol(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Function(decl) => names.contains(&decl.name.as_str()),
        ItemKind::Impl(decl) => {
            let ImplKind::Inherent(ty) = &decl.kind else { return false };
            let ty = match &ty.kind { TypeKind::Generic { base, .. } => base, _ => ty };
            matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|name| inherent.contains(&name.as_str())))
        }
        _ => false,
    });
    module
}

fn compiled_and_archived(units: &[&Module]) -> [verum_vbc::module::VbcModule; 2] {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("driver").with_validation());
    codegen.collect_unit_declarations(units).unwrap();
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(units, ItemFailurePolicy::Strict).unwrap();
    let mut module = codegen.finalize_module_from_state().unwrap();
    assert!(module.resolve_external_bands().is_empty());
    module.resolve_protocol_dispatch();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let archive = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    verum_vbc::validate::validate_module(&archive).unwrap();
    [module, archive]
}

#[test]
fn completion_moves_the_output_once_and_returns_the_losing_value() {
    let result = declarations(include_str!("../../../core/base/result.vr"), &["Result"], &[]);
    let poll = declarations(include_str!("../../../core/async/poll.vr"), &["Poll"], &[]);
    let memory = declarations(include_str!("../../../core/base/memory.vr"), &["replace"], &[]);
    let mut task = declarations(
        include_str!("../../../core/async/task.vr"), &["JoinError", "TaskOutcome"], &["TaskOutcome"],
    );
    let probe = Parser::new(r#"
        mount core.base.memory.replace;
        mount core.base.result.Result;
        mount core.async.poll.Poll;
        type Receipt is { left: Int, right: Int };
        fn lifecycle(left: Int, right: Int) -> Int {
            let mut normal: TaskOutcome<Receipt> = TaskOutcome.Pending;
            match normal.take_result() { Poll.Pending => {}, _ => return -1 };
            match normal.publish(Receipt { left, right }) { Result.Ok(()) => {}, _ => return -2 };
            if !normal.is_finished() || normal.request_cancel() { return -3; }
            let sum = match normal.take_result() {
                Poll.Ready(Result.Ok(receipt)) => receipt.left + receipt.right,
                _ => return -4,
            };
            let mut cancelled: TaskOutcome<Receipt> = TaskOutcome.Pending;
            if !cancelled.request_cancel() || cancelled.request_cancel() { return -5; }
            match cancelled.take_result() { Poll.Pending => {}, _ => return -6 };
            match cancelled.publish(Receipt { left: 19, right: 23 }) {
                Result.Err(rejected) => if rejected.left + rejected.right != 42 { return -7; },
                _ => return -8,
            };
            if cancelled.is_finished() || cancelled.was_cancelled() { return -9; }
            cancelled.fail(JoinError.Cancelled);
            match cancelled.take_result() { Poll.Ready(Result.Err(JoinError.Cancelled)) => {}, _ => return -10 };
            if !cancelled.was_cancelled() || !cancelled.is_finished() { return -11; }
            let mut failed: TaskOutcome<Receipt> = TaskOutcome.Pending;
            failed.fail(JoinError.Panicked);
            match failed.take_result() { Poll.Ready(Result.Err(JoinError.Panicked)) => sum, _ => -12 }
        }
        fn twice() -> Poll<Result<Int,JoinError>> {
            let mut outcome: TaskOutcome<Int> = TaskOutcome.Pending;
            outcome.publish(73);
            outcome.take_result();
            outcome.take_result()
        }
    "#).parse_module().unwrap();
    task.items.extend(probe.items);
    for module in compiled_and_archived(&[&memory, &poll, &result, &task]) {
        let lifecycle = module.find_function_by_name("core.async.task.lifecycle").unwrap();
        let twice = module.find_function_by_name("core.async.task.twice").unwrap();
        let mut vm = Interpreter::new(module.into());
        for (left, right) in [(37, 36), (-9, 12)] {
            let args = [verum_vbc::Value::from_i64(left), verum_vbc::Value::from_i64(right)];
            assert_eq!(vm.execute_function_with_args(lifecycle, &args).unwrap().try_as_i64(), Some(left + right));
        }
        assert!(vm.execute_function(twice).unwrap_err().to_string()
            .contains("JoinHandle polled after completion"));
    }
}

const PROBE: &str = r#"
    mount core.base.maybe.Maybe;
    mount core.async.future.Future;
    mount core.async.poll.Poll;
    mount core.async.waker.{Context, noop_waker};
    type Receipt is { base: Int, increase: Int };
    type YieldReceipt is { base: Int, increase: Int, polls: Int };
    implement Future for YieldReceipt {
        type Output = Receipt;
        fn poll(&mut self, _cx: &mut Context) -> Poll<Receipt> {
            self.polls = self.polls + 1;
            match self.polls {
                1 => Poll.Pending,
                2 => Poll.Ready(Receipt { base: self.base, increase: self.increase }),
                _ => panic("future polled after completion"),
            }
        }
    }
    fn drive(base: Int, increase: Int) -> Int {
        let mut driver: TaskState<YieldReceipt> = TaskState.new(YieldReceipt { base, increase, polls: 0 });
        let waker = noop_waker();
        let mut cx = Context.from_waker(&waker);
        match driver.poll(&mut cx) { Poll.Pending => {}, _ => return -1 };
        match driver.poll(&mut cx) { Poll.Ready(()) => {}, _ => return -2 };
        match driver.poll(&mut cx) { Poll.Ready(()) => {}, _ => return -3 };
        let receipt: Receipt = driver.into_result();
        receipt.base + receipt.increase
    }
    fn premature() -> Receipt {
        let driver: TaskState<YieldReceipt> = TaskState.new(YieldReceipt { base: 1, increase: 2, polls: 0 });
        driver.into_result()
    }
    fn pending_wait() -> Int {
        let start = monotonic_nanos();
        let receipt = block_on(YieldReceipt { base: 37, increase: 36, polls: 0 });
        if receipt.base + receipt.increase != 73 { return -1; }
        (monotonic_nanos() - start) as Int
    }
"#;

#[test]
fn task_driver_preserves_the_pending_future_and_its_concrete_output() {
    let module = joined_task::module_with_probe(PROBE);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [module, wire] {
        let drive = module
            .find_function_by_name("core.async.executor.drive")
            .unwrap();
        let premature = module
            .find_function_by_name("core.async.executor.premature")
            .unwrap();
        let pending_wait = module.find_function_by_name("core.async.executor.pending_wait").unwrap();
        let block_on = module.find_function_by_name("core.async.executor.block_on").unwrap();
        let descriptor = module.get_function(block_on).unwrap();
        let start = descriptor.bytecode_offset as usize;
        let body = verum_vbc::bytecode::decode_instructions(
            &module.bytecode[start..start + descriptor.bytecode_length as usize],
        ).unwrap();
        assert!(body.iter().any(|op| matches!(op, verum_vbc::Instruction::TimeExtended { sub_op, .. }
            if *sub_op == verum_vbc::instruction::TimeSubOpcode::SleepNanos as u8)), "{body:?}");
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (base, increase) in [(37, 36), (-9, 12)] {
            let arguments = [
                verum_vbc::Value::from_i64(base),
                verum_vbc::Value::from_i64(increase),
            ];
            let value = vm.execute_function_with_args(drive, &arguments).unwrap();
            assert_eq!(value.try_as_i64(), Some(base + increase));
        }
        let error = vm.execute_function(premature).unwrap_err();
        assert!(
            error
                .to_string()
                .contains("task result requested before completion"),
            "{error}"
        );
        let elapsed = vm.execute_function(pending_wait).unwrap().try_as_i64().unwrap();
        assert!(elapsed >= 50_000, "50 microsecond poll backoff took {elapsed}ns");
    }
}

#[test]
fn local_futures_follow_their_wakers_and_can_submit_during_poll() {
    let module = joined_task::module_with_probe(include_str!("fixtures/owner_local_task.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [module, wire] {
        let entries = ["explicit_wake", "runtime_drives_local_timer", "affine_output"].map(|name| {
            let entry = module.find_function_by_name(&format!("core.async.executor.probe_{name}")).unwrap();
            (name, entry)
        });
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, entry) in entries {
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1), "{name}");
        }
    }
}

#[path = "fixtures/joined_task.rs"]
mod joined_task;

fn ready_future_module(probe: &str) -> verum_vbc::VbcModule {
    joined_task::module_from_units(
        "base/memory.vr replace
base/maybe.vr Maybe Maybe<T>.take mount:replace_value
base/mod.vr Maybe
async/poll.vr Poll
async/waker.vr RawWakerVTable RawWakerVTable.new RawWaker RawWaker.new Waker Context Context.from_waker noop_clone noop_wake noop_wake_by_ref noop_drop noop_vtable NOOP_WAKER noop_context
async/future.vr Future ReadyFuture Future@ReadyFuture<T>.poll ready IntoFuture IntoFuture@F.into_future
async/select.vr SelectReadyFuture ReadyFuture mount:Maybe
async/executor.vr MainPollStep MainPollDriver MainPollFrame MainPollFrame<F>.new MainPollDriver@MainPollFrame<F>.poll_once",
        "async/executor.vr",
        probe,
        &[],
    )
}

#[test]
fn ready_future_output_survives_the_select_modules_alias() {
    let module = ready_future_module(
        r#"
            fn probe_ready_output() -> Int {
                let frame = MainPollFrame<ReadyFuture<Int>>.new(ready(37), noop_context());
                match frame.step() {
                    MainPollStep.Finished(value) => value,
                    MainPollStep.Waiting(_) => -1,
                }
            }
        "#,
    );
    joined_task::check_both_images(module, "core.async.executor.probe_ready_output", 37);
}

#[test]
fn generic_poll_return_uses_the_future_output_witness() {
    // ReadyFuture implements both Future and IntoFuture. The bound on F
    // selects the declaring protocol for the returned Output.
    let module = ready_future_module(
        r#"
            fn drive<F: Future>(future: F) -> F.Output {
                let frame = MainPollFrame<F>.new(future, noop_context());
                match frame.step() {
                    MainPollStep.Finished(value) => { return value; },
                    MainPollStep.Waiting(_) => unreachable(),
                }
            }
            fn probe_ready_output() -> Int { drive(ready(37)) }
        "#,
    );
    joined_task::check_both_images(module, "core.async.executor.probe_ready_output", 37);
}

fn check_shared_ownership(probes: &[&str]) {
    let module = joined_task::module_with_probe_in("base/memory.vr", include_str!("fixtures/shared_retirement.vr"));
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, module) in [("source", module), ("wire", wire)] {
        let entries: verum_common::List<_> = probes.iter().map(|name| {
            (name, module.find_function_by_name(&format!("core.base.memory.{name}")).unwrap())
        }).collect();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, entry) in entries {
            let result = vm.execute_function(entry).unwrap_or_else(|err| panic!("{layer} {name}: {err}"));
            assert_eq!(result.try_as_i64(), Some(1), "{layer} {name}");
        }
    }
}

#[test]
fn copied_weak_observers_remain_balanced_after_the_strong_payload_retires() {
    let module = joined_task::module_from_units(
        &joined_task::probe_source("counted_weak.symbols"), "base/memory.vr",
        &joined_task::probe_source("counted_weak.vr"), &[],
    );
    joined_task::check_both_images(module, "core.base.memory.counted_observer_checks", 73);
}

#[test]
fn last_weak_releases_the_allocation_after_its_value_retires() {
    check_shared_ownership(&["reentrant_weak_release", "extraction_with_observer"]);
}

#[test]
fn copy_on_write_isolates_strong_and_weak_owners() {
    check_shared_ownership(&["mutate_sole_owner", "detach_strong_peer", "detach_weak_observer"]);
}

#[test]
fn idle_turn_fires_due_timers_and_leaves_future_deadlines_parked() {
    let module = joined_task::module_with_probe(r#"
        type TimerWhen is At(UInt64) | DuringPoll;
        type TimerChild is { when: TimerWhen, registered: Bool };
        implement Send for TimerChild {}
        implement Future for TimerChild {
            type Output = Int;
            fn poll(&mut self, cx: &mut Context) -> Poll<Int> {
                if self.registered { return Poll.Ready(73); }
                self.registered = true;
                let owner = current_runtime().expect("timer child polled outside its runtime");
                let deadline: UInt64 = match &self.when {
                    TimerWhen.At(stamp) => *stamp,
                    TimerWhen.DuringPoll => monotonic_nanos() + 1,
                };
                owner.register_timer(deadline, cx.waker().clone());
                if self.when is TimerWhen.DuringPoll {
                    while monotonic_nanos() < deadline {}
                }
                Poll.Pending
            }
        }
        fn probe_idle_timer() -> Int {
            let runtime = AsyncRuntime.new();
            let due = runtime.spawn(TimerChild { when: TimerWhen.At(0), registered: false });
            if runtime.run_until_idle() != 1 || !due.is_finished() { return -1; }
            let elapsed = runtime.spawn(TimerChild { when: TimerWhen.DuringPoll, registered: false });
            if runtime.run_until_idle() != 0 || elapsed.is_finished() { return -5; }
            if runtime.run_until_idle() != 1 || !elapsed.is_finished() { return -6; }
            let later = runtime.spawn(TimerChild { when: TimerWhen.At(0x7fff_ffff_ffff_ffff), registered: false });
            if runtime.run_until_idle() != 0 || later.is_finished() { return -2; }
            let polls = runtime.total_polls();
            if runtime.run_until_idle() != 0 || runtime.total_polls() != polls { return -3; }
            runtime.register_timer(0, create_runtime_waker(later.id().as_int(), &runtime));
            if runtime.run_until_idle() == 1 && later.is_finished() { 1 } else { -4 }
        }
    "#);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [module, wire] {
        let entry = module.find_function_by_name("core.async.executor.probe_idle_timer").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(1));
    }
}

#[test]
fn joined_task_retires_the_pending_future_before_publishing_its_result() {
    let module = joined_task::module();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [module, wire] {
        let drive = module.find_function_by_name("core.async.executor.drive_join").unwrap();
        let blocking = module.find_function_by_name("core.async.executor.probe_blocking_join").unwrap();
        let queued = [
            "probe_scheduler_join", "probe_scheduler_cancellation", "probe_scheduler_owned_output",
            "probe_shared_payload", "probe_released_shared_payload", "probe_mutex_payload",
            "probe_join_set", "probe_detached_join_set", "probe_owned_blocking_input",
        ].map(|name| (name, module.find_function_by_name(&format!("core.async.executor.{name}")).unwrap()));
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, entry) in queued {
            let result = vm.execute_function(entry).unwrap_or_else(|error| panic!("{name}: {error}"));
            assert_eq!(result.try_as_i64(), Some(1), "{name}");
        }
        for (panics, expected) in [(false, 73), (true, -1)] {
            let args = [verum_vbc::Value::from_bool(panics)];
            let result = vm.execute_function_with_args(blocking, &args).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "blocking operation panics={panics}");
        }
        for (cancel, expected) in [(false, 73), (true, 1)] {
            let args = [verum_vbc::Value::from_bool(cancel)];
            let result = vm.execute_function_with_args(drive, &args).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected), "cancel={cancel}");
        }
    }
}
