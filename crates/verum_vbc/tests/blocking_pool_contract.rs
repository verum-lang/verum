//! Exercise the complete standard-library blocking pool through serialized VBC.
use verum_ast::{ItemKind, Module};
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    interpreter::{Interpreter, InterpreterError},
    module::VbcModule,
};

fn parse(source: &str) -> Module {
    Parser::new(source).parse_module().expect("source grammar")
}

fn compiled(modules: &[&Module]) -> VbcModule {
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("app"));
    codegen.collect_unit_declarations(modules).unwrap();
    codegen.resolve_pending_imports();
    codegen
        .compile_unit_items(modules, ItemFailurePolicy::Strict)
        .unwrap();
    let mut module = codegen.finalize_module_from_state().unwrap();
    assert!(module.resolve_external_bands().is_empty());
    module.synthesize_intrinsic_band_wrappers();
    module.resolve_protocol_dispatch();
    let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&wire).unwrap();
    verum_vbc::validate::validate_module(&module).unwrap();
    module
}

fn execute(module: VbcModule) -> Result<i64, InterpreterError> {
    let entry = module.find_function_by_name("app.probe").expect("probe");
    let mut vm = Interpreter::new(module.into());
    vm.run_global_ctors()?;
    Ok(vm
        .execute_function(entry)?
        .try_as_i64()
        .expect("integer result"))
}

fn standard_pool() -> (Module, Module) {
    let mut protocols = parse(include_str!("../../../core/base/protocols.vr"));
    protocols.items.retain(|item| {
        matches!(item.kind, ItemKind::Module(_))
            || item
                .kind
                .type_or_protocol_name()
                .is_some_and(|name| name.as_str() == "Drop")
    });
    assert!(
        protocols
            .items
            .iter()
            .any(|item| item.kind.type_or_protocol_name().is_some())
    );
    let pool = parse(include_str!("../../../core/runtime/pool.vr"));
    (protocols, pool)
}

#[test]
fn public_pool_lifecycle_examples_execute_from_the_actual_test_sources() {
    let (protocols, pool) = standard_pool();
    let tests = parse(include_str!(
        "../../../core-tests/runtime/pool/unit_test.vr"
    ));
    let module = compiled(&[&protocols, &pool, &tests]);
    let mut vm = Interpreter::new(module.into());
    vm.run_global_ctors().unwrap();
    for name in [
        "worker_count_default_executes",
        "completed_task_outlives_its_local_pool",
        "a_job_can_be_discarded_before_another_is_collected",
    ] {
        let entry = vm
            .module()
            .find_function_by_name(&format!("pool_contracts.{name}"))
            .unwrap_or_else(|| panic!("missing registered test {name}"));
        vm.execute_function(entry)
            .unwrap_or_else(|error| panic!("{name}: {error}"));
    }
}

#[test]
fn worker_results_remain_owned_by_the_original_handle() {
    let (protocols, pool) = standard_pool();
    let app = parse(
        r#"
       module app;
       mount core.runtime.pool.ThreadPool;
       fn triple(x: Int) -> Int { x * 3 }
       fn probe() -> Int {
           let pool = ThreadPool.new(2);
           let mut first = pool.submit(triple, 15);
           let initial = first.join();
           let mut second = ThreadPool.global_submit(triple, 9);
           let repeated = first.join();
           initial + repeated + second.join() + 1
       }
    "#,
    );
    assert_eq!(execute(compiled(&[&protocols, &pool, &app])).unwrap(), 73);
}

#[test]
fn exact_registered_identities_work_through_renamed_declarations() {
    let app = parse(
        r#"
       module app;
       @intrinsic("pool_create") fn open(n: Int) -> Int;
       @intrinsic("pool_submit") fn schedule(id: Int, callback: fn(Int) -> Int, value: Int) -> Int;
       @intrinsic("pool_await") fn read(id: Int) -> Int;
       @intrinsic("pool_destroy") fn close(id: Int);
       fn increment(x: Int) -> Int { x + 1 }
       fn probe() -> Int {
           let pool = open(1); let id = schedule(pool, increment, 41);
           close(pool); read(id)
       }
    "#,
    );
    assert_eq!(execute(compiled(&[&app])).unwrap(), 42);
}

#[test]
fn transfer_requires_a_captureless_callable_even_behind_an_indirect_parameter() {
    let (protocols, pool) = standard_pool();
    for (setup, callback, expected) in [
        ("", "double", Some(42)),
        ("let bias = 3;", "|x: Int| x + bias", None),
        (
            "let mut local = 3; let reference = &mut local;",
            "|x: Int| { *reference += x; *reference }",
            None,
        ),
    ] {
        let app = parse(&format!(
            r#"
            module app;
            mount core.runtime.pool.{{ThreadPool, PoolTaskHandle}};
            fn double(x: Int) -> Int {{ x * 2 }}
            fn queue(callback: fn(Int) -> Int) -> PoolTaskHandle {{
                ThreadPool.global_submit(callback, 21)
            }}
            fn submit_from_caller() -> PoolTaskHandle {{
                {setup} let callback: fn(Int) -> Int = {callback}; queue(callback)
            }}
            fn probe() -> Int {{ let mut handle = submit_from_caller(); handle.join() }}
        "#
        ));
        let result = execute(compiled(&[&protocols, &pool, &app]));
        if let Some(value) = expected {
            assert_eq!(result.unwrap(), value);
        } else {
            assert!(
                matches!(&result, Err(InterpreterError::Panic { message })
                if message == verum_vbc::intrinsics::registry::PoolOperation::CAPTURE_REFUSAL),
                "{setup}: {result:?}"
            );
        }
    }
}

#[test]
fn foreign_identity_and_retired_pool_cannot_run_a_callback() {
    let app = parse(
        r#"
        module app;
        @intrinsic("foreign.pool_global_submit") fn impostor(f: fn(Int) -> Int, n: Int) -> Int;
        fn double(x: Int) -> Int { x * 2 }
        fn probe() -> Int { impostor(double, 17) }
    "#,
    );
    assert!(matches!(execute(compiled(&[&app])),
        Err(InterpreterError::UnsupportedIntrinsic { intrinsic, .. }) if intrinsic.as_str() == "foreign.pool_global_submit"));

    let app = parse(
        r#"
        module app;
        @intrinsic("pool_submit") fn schedule(p: Int, f: fn(Int) -> Int, n: Int) -> Int;
        @intrinsic("pool_create") fn open(n: Int) -> Int;
        @intrinsic("pool_destroy") fn close(n: Int);
        fn double(x: Int) -> Int { x * 2 }
        fn probe() -> Int { let b = open(2); close(b); schedule(b, double, 17) }
    "#,
    );
    assert!(matches!(execute(compiled(&[&app])),
        Err(InterpreterError::Panic { message }) if message.contains("closed or unknown")));
}

#[test]
fn erased_integer_or_wrong_callback_signature_cannot_enter_the_pool() {
    for signature in ["Int", "fn(Bool) -> Int", "fn(Int) -> Bool"] {
        let app = parse(&format!(
            r#"
            module app;
            @intrinsic("pool_global_submit") fn schedule(f: {signature}, n: Int) -> Int;
            fn probe() -> Int {{ schedule(0, 0) }}
        "#
        ));
        let result = execute(compiled(&[&app]));
        assert!(
            matches!(&result, Err(InterpreterError::InvalidBytecode { message, .. })
            if message.contains("incompatible worker pool signature")),
            "{signature}: {result:?}"
        );
    }
}

#[test]
fn invalid_worker_counts_cannot_publish_a_live_pool() {
    for count in ["0", "-1", "9223372036854775807"] {
        let app = parse(&format!(
            r#"
            module app;
            @intrinsic("pool_create") fn open(n: Int) -> Int;
            fn probe() -> Int {{ open({count}) }}
        "#
        ));
        let result = execute(compiled(&[&app]));
        assert!(
            matches!(result, Err(InterpreterError::Panic { message }) if message == "invalid blocking worker count")
        );
    }
}

#[test]
fn dispatch_runs_each_callback_without_allocating_a_receipt() {
    let (protocols, pool) = standard_pool();
    let app = parse(r#"
        module app;
        mount core.runtime.pool.ThreadPool;
        static mut TOTAL: Int = 0;
        fn record(n: Int) { unsafe { TOTAL = TOTAL + n; } }
        fn read(_: Int) -> Int { unsafe { TOTAL } }
        fn dispatch(f: fn(Int)) { ThreadPool.global_dispatch(f, 36); }
        fn probe() -> Int {
            let pool = ThreadPool.new(1);
            pool.dispatch(record, 37);
            dispatch(record);
            let mut handle = pool.submit(read, 0);
            handle.join()
        }
    "#);
    assert_eq!(execute(compiled(&[&protocols, &pool, &app])).unwrap(), 73);

    let no_receipt = parse(r#"
        module app;
        @intrinsic("pool_create") fn open(n: Int) -> Int;
        @intrinsic("pool_global_dispatch") fn dispatch(f: fn(Int), n: Int);
        fn observe(_: Int) {}
        fn probe() -> Int {
            let before = open(1);
            dispatch(observe, 73);
            open(1) - before
        }
    "#);
    assert_eq!(execute(compiled(&[&no_receipt])).unwrap(), 1);
}

#[test]
fn dispatch_preserves_callback_signature_and_capture_refusals() {
    let (protocols, pool) = standard_pool();
    let captured = parse(r#"
        module app;
        mount core.runtime.pool.ThreadPool;
        fn dispatch(f: fn(Int)) { ThreadPool.global_dispatch(f, 37); }
        fn probe() -> Int {
            let mut value = 1;
            let reference = &mut value;
            dispatch(|n| { *reference = n; });
            value
        }
    "#);
    assert!(matches!(execute(compiled(&[&protocols, &pool, &captured])),
        Err(InterpreterError::Panic { message }) if message == verum_vbc::intrinsics::registry::PoolOperation::CAPTURE_REFUSAL));
    let wrong_result = parse(r#"
        module app;
        @intrinsic("pool_global_dispatch") fn dispatch(f: fn(Int) -> Int, n: Int);
        fn identity(n: Int) -> Int { n }
        fn probe() -> Int { dispatch(identity, 37); 73 }
    "#);
    assert!(matches!(execute(compiled(&[&wrong_result])),
        Err(InterpreterError::InvalidBytecode { message, .. }) if message.contains("incompatible worker pool signature")));
}

#[test]
fn async_dispatch_keeps_a_suspended_owner_in_its_original_vm() {
    let (protocols, pool) = standard_pool();
    let app = parse(r#"
        module core.runtime.pool_contracts;
        mount core.runtime.pool.{dispatch_async_worker, poll_workers};
        mount core.base.protocols.Drop;
        static mut TOTAL: Int = 0;
        static mut DROPS: Int = 0;
        type affine Ticket is { delta: Int };
        implement Drop for Ticket {
            fn drop(&mut self) { unsafe { DROPS += 1; } }
        }
        async fn checkpoint() -> Int { 0 }
        async fn record(n: Int) {
            let ticket = Ticket { delta: n + 1 };
            unsafe { TOTAL = n; }
            let _ = checkpoint().await;
            unsafe { TOTAL += ticket.delta; }
        }
        fn read() -> Int { unsafe { TOTAL * 10 + DROPS } }
        fn start() -> Int { dispatch_async_worker(record, 36); read() }
        fn resume() -> Int { poll_workers(); read() }
    "#);
    let image = std::sync::Arc::new(compiled(&[&protocols, &pool, &app]));
    let start = image.find_function_by_name("core.runtime.pool_contracts.start").unwrap();
    let resume = image.find_function_by_name("core.runtime.pool_contracts.resume").unwrap();
    let read = image.find_function_by_name("core.runtime.pool_contracts.read").unwrap();
    let mut first = Interpreter::try_new_validated(image.clone()).unwrap();
    let mut second = Interpreter::try_new_validated(image).unwrap();
    first.run_global_ctors().unwrap();
    second.run_global_ctors().unwrap();
    assert_eq!(first.execute_function(start).unwrap().try_as_i64(), Some(0));
    assert_eq!(second.execute_function(resume).unwrap().try_as_i64(), Some(0));
    assert_eq!(first.execute_function(resume).unwrap().try_as_i64(), Some(360));
    assert_eq!(first.execute_function(resume).unwrap().try_as_i64(), Some(731));
    assert_eq!(first.execute_function(resume).unwrap().try_as_i64(), Some(731));
    assert_eq!(second.execute_function(read).unwrap().try_as_i64(), Some(0));
}

#[test]
fn a_detached_global_callback_reports_a_panic_after_suspension() {
    let (protocols, pool) = standard_pool();
    let app = parse(r#"
        module app;
        @intrinsic("pool_global_dispatch_async") fn dispatch_async_worker(entry: async fn(Int), packet: Int);
        async fn checkpoint() -> Int { 0 }
        async fn fail(n: Int) {
            let _ = checkpoint().await;
            if n == 73 { panic("worker failed after yielding"); }
        }
        fn probe() -> Int {
            dispatch_async_worker(fail, 73);
            let _ = checkpoint().await;
            let _ = checkpoint().await;
            0
        }
    "#);
    let error = execute(compiled(&[&protocols, &pool, &app])).unwrap_err();
    assert!(error.to_string().contains("worker failed after yielding"), "{error}");
}

#[test]
fn pool_dispatch_validates_the_async_entry_signature_and_rejects_borrowed_captures() {
    for (name, signature) in [
        ("pool_global_dispatch", "async fn(Int)"),
        ("pool_global_dispatch_async", "fn(Int)"),
        ("pool_global_dispatch_async", "async fn(Bool)"),
        ("pool_global_dispatch_async", "async fn(Int) -> Int"),
    ] {
        let app = parse(&format!(r#"
            module app;
            @intrinsic("{name}") fn submit(entry: {signature}, address: Int);
            fn probe() -> Int {{ submit(0, 0); 73 }}
        "#));
        assert!(matches!(execute(compiled(&[&app])),
            Err(InterpreterError::InvalidBytecode { message, .. }) if message.contains("incompatible worker pool signature")),
            "{name} accepted {signature}");
    }
    let (protocols, pool) = standard_pool();
    let app = parse(r#"
        module app;
        @intrinsic("pool_global_dispatch_async") fn dispatch_async_worker(entry: async fn(Int), packet: Int);
        fn probe() -> Int {
            let mut observed = 0;
            let reference = &mut observed;
            dispatch_async_worker(async |n: Int| { *reference = n; }, 73);
            observed
        }
    "#);
    assert!(matches!(execute(compiled(&[&protocols, &pool, &app])),
        Err(InterpreterError::Panic { message }) if message == verum_vbc::intrinsics::registry::PoolOperation::CAPTURE_REFUSAL));
}

#[test]
fn global_dispatch_checks_the_actual_entry_before_scheduling() {
    use verum_vbc::Value;
    for (intrinsic, mode) in [
        ("pool_global_dispatch", ""),
        ("pool_global_dispatch_async", "async "),
    ] {
        let app = parse(&format!(
            r#"
            module app;
            @intrinsic("{intrinsic}") fn dispatch(entry: {mode}fn(Int), packet: Int);
            {mode}fn valid(n: Int) {{ }}
            {mode}fn invalid(a: Int, b: Int) {{ }}
            fn probe(entry: {mode}fn(Int)) -> Int {{ dispatch(entry, 37); 73 }}
        "#
        ));
        for callee in ["app.valid", "app.invalid"] {
            let module = compiled(&[&app]);
            let probe = module.find_function_by_name("app.probe").unwrap();
            let entry = module.find_function_by_name(callee).unwrap();
            let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
            vm.state.tasks.enable_diagnostics(4).unwrap();
            let result = vm.execute_function_with_args(probe, &[Value::from_function(entry)]);
            if callee == "app.valid" {
                assert_eq!(result.unwrap().as_i64(), 73);
            } else {
                assert!(
                    matches!(&result,Err(InterpreterError::InvalidOperand {message}) if message.starts_with("CallClosure argument count mismatch")),
                    "{intrinsic}: {result:?}"
                );
                assert!(vm.state.tasks.diagnostics_report().unwrap().rows.is_empty());
            }
        }
    }
}
