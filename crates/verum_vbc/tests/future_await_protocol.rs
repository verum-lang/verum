#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::interpreter::Interpreter;

// A minimal protocol environment isolates await lowering from archive loading.
// The runtime objects follow the same ownership shape as core.async.waker.
const ENV: &str = r#"
type Poll<T> is Ready(T) | Pending;
type Waker is { marker: Int };
type Context is { waker: &Waker };
implement Context {
    fn from_waker(waker: &Waker) -> Context { Context { waker: waker } }
}
fn noop_waker() -> Waker { Waker { marker: 0 } }
type Thread is ();
implement Thread { fn yield_now() {} }
// A bare homonym must never be selected as the driver's synchronous yield.
fn yield_now() { panic("wrong yield_now binding"); }
type Future is protocol {
    type Output;
    fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>;
};
"#;

fn run(body: &str) -> i64 {
    let source = format!("{ENV}\n{body}");
    let ast = Parser::new(&source).parse_module().expect("parse");
    let module = VbcCodegen::with_config(CodegenConfig::new("future_pins"))
        .compile_module(&ast)
        .expect("compile");
    let entry = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|n| n == "probe" || n.ends_with(".probe"))
        })
        .expect("probe")
        .id;
    let value = Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .expect("execute");
    assert!(value.is_int(), "expected Int, got {value:?}");
    value.as_i64()
}

#[test]
fn await_polls_a_future_until_ready_and_preserves_its_mutable_state() {
    assert_eq!(
        run(r#"
type Count is { remaining: Int };
implement Future for Count {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> {
        if self.remaining > 0 {
            self.remaining = self.remaining - 1;
            Poll.Pending
        } else { Poll.Ready(7) }
    }
}
async fn probe() -> Int { Count { remaining: 3 }.await }
"#),
        7
    );
}

#[test]
fn await_preserves_result_polarity_and_nested_payloads() {
    assert_eq!(
        run(r#"
type Result<T, E> is Ok(T) | Err(E);
type Answer is { value: Int };
implement Future for Answer {
    type Output = Result<Int, Int>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Result<Int, Int>> {
        if self.value > 0 { Poll.Ready(Result.Ok(self.value)) }
        else { Poll.Ready(Result.Err(5)) }
    }
}
async fn probe() -> Int {
    let good = match (Answer { value: 7 }.await) { Result.Ok(v) => v, Result.Err(_) => 1000 };
    let bad = match (Answer { value: 0 }.await) { Result.Ok(_) => 1000, Result.Err(v) => v };
    good + bad
}
"#),
        12
    );
}

#[test]
fn await_writes_through_a_reference_captured_by_the_future() {
    assert_eq!(
        run(r#"
type Writer is { target: &mut Int };
implement Future for Writer {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> {
        *self.target = 41;
        Poll.Ready(1)
    }
}
async fn probe() -> Int {
    let mut value = 0;
    let count = Writer { target: &mut value }.await;
    value + count
}
"#),
        42
    );
}

#[test]
fn an_inherent_poll_method_does_not_make_a_value_a_future() {
    assert_eq!(
        run(r#"
type Ordinary is { value: Int };
implement Ordinary {
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(1000) }
}
async fn probe() -> Int { let value = Ordinary { value: 7 }.await; value.value }
"#),
        7
    );
}

#[test]
fn eager_async_results_remain_values() {
    assert_eq!(
        run(r#"
async fn answer() -> Int { 7 }
async fn probe() -> Int { answer().await }
"#),
        7
    );
}

#[test]
fn keyword_tasks_do_not_borrow_a_same_named_library_future() {
    assert_eq!(
        run(r#"
type TaskHandle is { value: Int };
implement Future for TaskHandle {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.value) }
}
async fn probe() -> Int {
    let handle = spawn { 7 };
    let declared = TaskHandle { value: 9 };
    handle.await + declared.await
}
"#),
        16
    );
}

#[test]
fn collected_keyword_tasks_do_not_select_a_nominal_future() {
    assert_eq!(
        run(r#"
type TaskHandle is { value: Int };
implement Future for TaskHandle {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.value) }
}
async fn probe() -> Int {
    let mut pending = List.new();
    pending.push(spawn { 7 });
    pending.push(spawn { 9 });
    let mut total = 0;
    for handle in pending { total = total + handle.await; }
    total
}
"#),
        16
    );
}

#[test]
fn await_substitutes_multiple_parameters_in_a_nested_output() {
    assert_eq!(
        run(r#"
type Result<T, E> is Ok(T) | Err(E);
type OutputRecord<T> is { padding: Int, answer: T };
type Producer<T, E> is { answer: T, error: E };
implement<T, E> Future for Producer<T, E> {
    type Output = Result<OutputRecord<T>, E>;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Result<OutputRecord<T>, E>> {
        Poll.Ready(Result.Ok(OutputRecord { padding: 41, answer: self.answer }))
    }
}
async fn probe() -> Int {
    let producer: Producer<Int, Bool> = Producer { answer: 7, error: false };
    let output = producer.await;
    match output { Result.Ok(record) => record.answer, Result.Err(_) => 1000 }
}
"#),
        7
    );
}

#[test]
fn a_generic_future_preserves_its_output() {
    assert_eq!(
        run(r#"
type Immediate<T> is { value: T };
implement<T> Future for Immediate<T> {
    type Output = T;
    fn poll(&mut self, _cx: &mut Context) -> Poll<T> { Poll.Ready(self.value) }
}

async fn probe() -> Int {
    let future: Immediate<Int> = Immediate { value: 7 };
    future.await
}
"#),
        7
    );
}

#[test]
fn the_awaited_binding_uses_the_output_record_layout() {
    assert_eq!(
        run(r#"
type OutputRecord is { padding: Int, answer: Int };
type Producer is { answer: Int };
implement Future for Producer {
    type Output = OutputRecord;
    fn poll(&mut self, _cx: &mut Context) -> Poll<OutputRecord> {
        Poll.Ready(OutputRecord { padding: 41, answer: self.answer })
    }
}
async fn probe() -> Int {
    let output = Producer { answer: 7 }.await;
    output.answer
}
"#),
        7
    );
}

#[test]
fn pending_does_not_have_an_arbitrary_poll_count_limit() {
    assert_eq!(
        run(r#"
type Count is { remaining: Int };
implement Future for Count {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> {
        if self.remaining > 0 {
            self.remaining = self.remaining - 1;
            Poll.Pending
        } else { Poll.Ready(7) }
    }
}
async fn probe() -> Int { Count { remaining: 10001 }.await }
"#),
        7
    );
}

#[test]
fn await_calls_poll_rather_than_another_two_argument_impl_method() {
    assert_eq!(
        run(r#"
type Answer is { value: Int };
implement Future for Answer {
    type Output = Int;
    fn unrelated(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(1000) }
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.value) }
}
async fn probe() -> Int { Answer { value: 7 }.await }
"#),
        7
    );
}

#[test]
fn an_awaited_wrapper_preserves_the_inner_futures_record_layout() {
    assert_eq!(
        run(r#"
type Result<T, E> is Ok(T) | Err(E);
type UnrelatedLayout is { answer: Int, padding: Int };
type OutputRecord is { padding: Int, answer: Int };
type Inner is { answer: Int };
implement Future for Inner {
    type Output = OutputRecord;
    fn poll(&mut self, _cx: &mut Context) -> Poll<OutputRecord> {
        Poll.Ready(OutputRecord { padding: 41, answer: self.answer })
    }
}
type Wrapper<F> is { inner: F };
implement<F: Future> Future for Wrapper<F> {
    type Output = Result<F.Output, Bool>;
    fn poll(&mut self, cx: &mut Context) -> Poll<Result<F.Output, Bool>> {
        match self.inner.poll(cx) {
            Poll.Ready(value) => Poll.Ready(Result.Ok(value)),
            Poll.Pending => Poll.Pending,
        }
    }
}
async fn probe() -> Int {
    let wrapped: Wrapper<Inner> = Wrapper { inner: Inner { answer: 7 } };
    match wrapped.await {
        Result.Ok(record) => record.answer,
        Result.Err(_) => 1000,
    }
}
"#),
        7
    );
}

#[test]
fn qualified_future_poll_result_does_not_need_a_caller_mount() {
    let source = r#"
type Waker is { marker: Int };
type Context is { waker: &Waker };
implement Context {
    fn from_waker(waker: &Waker) -> Context { Context { waker: waker } }
}
fn noop_waker() -> Waker { Waker { marker: 0 } }
module library {
    public type Poll<T> is Pending | Ready(T);
    public type Future is protocol {
        type Output;
        fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>;
    };
    public type Answer is { value: Int };
    implement Future for Answer {
        type Output = Int;
        fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.value) }
    }
    public fn answer() -> Answer { Answer { value: 42 } }
}
module consumer {
    mount library.answer;
    public async fn probe() -> Int { answer().await }
}
"#;
    let ast = Parser::new(source).parse_module().expect("grammar");
    let module = VbcCodegen::new()
        .compile_module(&ast)
        .expect("qualified future await");
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name) == Some("consumer.probe"))
        .expect("consumer probe")
        .id;
    let result = Interpreter::new(Arc::new(module))
        .execute_function(entry)
        .expect("await");
    assert_eq!(result.as_i64(), 42);
}

#[test]
fn archived_future_await_uses_the_poll_result_descriptor() {
    use verum_common::Map;
    use verum_vbc::codegen::context::FunctionInfo;
    use verum_vbc::module::FunctionId;

    let ast = Parser::new(&format!(
        "module library;\n{ENV}\n{}",
        r#"
public type Answer is { value: Int };
implement Future for Answer {
    type Output = Int;
    fn poll(&mut self, _cx: &mut Context) -> Poll<Int> { Poll.Ready(self.value) }
}
"#
    ))
    .parse_module()
    .unwrap();
    let module = VbcCodegen::with_config(CodegenConfig::new("library"))
        .compile_module(&ast)
        .unwrap();
    let encoded = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&encoded).unwrap();
    for local_homonym in [false, true] {
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("consumer"));
        let homonym = if local_homonym {
            "type Poll<T> is Pending | Ready(T);"
        } else {
            ""
        };
        let caller = Parser::new(&format!(
            r#"
module consumer;
{homonym}
async fn probe() -> Int {{
    let future = library.Answer {{ value: 42 }};
    future.await
}}
"#
        ))
        .parse_module()
        .unwrap();
        consumer.collect_unit_declarations(&[&caller]).unwrap();
        // Import the serialized callable descriptors, as the application
        // loader does. Constructor aliases are deliberately absent.
        let mut remap = Map::new();
        for (index, function) in module.functions.iter().enumerate() {
            let id = FunctionId(7000 + index as u32);
            let name = module.get_string(function.name).unwrap();
            let name = name.strip_prefix("library.").unwrap_or(name);
            let info = FunctionInfo {
                id,
                param_count: function.params.len(),
                return_type: Some(function.return_type.clone()),
                return_type_name: function
                    .return_type_name
                    .and_then(|id| module.get_string(id))
                    .map(str::to_owned),
                ..Default::default()
            };
            consumer
                .ctx_mut()
                .register_function(name.to_owned(), info.clone());
            consumer
                .ctx_mut()
                .register_function(format!("library.{name}"), info);
            remap.insert(function.id.0, id);
        }
        consumer.import_archive_module_types(&module);
        consumer.merge_archive_function_bodies(&module, &remap.into());
        let compiled = consumer
            .compile_function_bodies(&caller)
            .expect("archive Future await");
        let probe = compiled
            .functions
            .iter()
            .find(|f| compiled.get_string(f.name) == Some("consumer.probe"))
            .expect("consumer probe");
        assert!(
            probe
                .instructions
                .as_deref()
                .unwrap()
                .iter()
                .any(|instruction| {
                    matches!(
                        instruction,
                        verum_vbc::instruction::Instruction::IsVar { tag: 0, .. }
                    )
                }),
            "library Ready is tag zero, regardless of caller Poll"
        );
        let entry = probe.id;
        let result = Interpreter::new(Arc::new(compiled))
            .execute_function(entry)
            .expect("archived Future executes");
        assert_eq!(result.as_i64(), 42);
    }
}

#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

#[test]
fn temporary_and_borrowed_futures_keep_their_owners_on_ready_and_unwind() {
    let source = stdlib_client::module(
        include_str!("fixtures/await_owned_unwind.symbols"),
        include_str!("fixtures/await_owned_unwind.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, image) in [("source", source), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, expected) in [
            ("probe_normal", 133),
            ("probe_error", 127),
            ("probe_borrowed", 133),
            ("probe_borrowed_error", 127),
        ] {
            let entry = vm
                .state
                .module
                .find_function_by_name(&format!("nursery_owned_poll.{name}"))
                .unwrap();
            let value = vm.execute_function(entry).unwrap();
            assert_eq!(value.try_as_i64(), Some(expected), "{layer} {name}");
        }
    }
}

#[test]
fn registered_runtime_runs_tasks_awaited_by_a_sibling() {
    let program = concat!(
        include_str!("../../../core-tests/async/executor/protocol_await_test.vr"),
        "\nfn probe_registered_await() -> Int {",
        "test_waiting_join_handle_runs_and_observes_woken_child();",
        "test_join_handle_with_ready_child_retains_result();",
        "test_waiting_task_can_reach_an_already_queued_sibling();",
        "test_waiting_join_handle_observes_timer_wake();",
        "test_standalone_future_still_repolls_after_yield(); 1 }",
    );
    let module = joined_task::module_with_rosters("async/executor.vr", program, &["protocol_await.symbols"]);
    joined_task::check_both_images(module, "core.async.executor.probe_registered_await", 1);
}
