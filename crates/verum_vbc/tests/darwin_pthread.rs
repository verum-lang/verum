#![cfg(all(target_os = "macos", feature = "ffi"))]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::{
    VbcModule,
    interpreter::{Interpreter, InterpreterError},
};

fn images(symbols: &str, client: &str) -> [VbcModule; 2] {
    let source = stdlib_client::module(symbols, client);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    [source, wire]
}

#[test]
fn pthread_spawn_checks_the_environment_before_requesting_a_native_thread() {
    let symbols = include_str!("fixtures/darwin_pthread.symbols");
    for (client, entry, accepted) in [
        (
            include_str!("fixtures/darwin_pthread_refusal.vr"),
            "refused_worker.probe_captured",
            false,
        ),
        (
            include_str!("fixtures/darwin_pthread.vr"),
            "darwin_worker.probe_native",
            true,
        ),
        (
            include_str!("fixtures/darwin_pthread_empty_closure.vr"),
            "darwin_empty_worker.probe_empty",
            true,
        ),
    ] {
        for image in images(symbols, client) {
            let id = image.find_function_by_name(entry).unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            vm.run_global_ctors().unwrap();
            let result = vm.execute_function(id);
            if accepted {
                assert!(
                    matches!(result, Err(InterpreterError::UnsupportedRuntimeOperation { operation, reason })
                    if operation == "pthread_create" && reason.contains("isolated concurrent VM execution"))
                );
            } else {
                assert_eq!(result.unwrap().try_as_i64(), Some(73));
            }
        }
    }
}

#[test]
fn darwin_mutex_condition_and_once_use_independent_live_storage() {
    for image in images(
        include_str!("fixtures/darwin_sync.symbols"),
        include_str!("fixtures/darwin_sync.vr"),
    ) {
        let entry = image
            .find_function_by_name("darwin_sync_client.probe_objects")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn runtime_thread_validates_the_callback_before_requesting_a_native_thread() {
    for image in images(
        include_str!("fixtures/runtime_thread.symbols"),
        include_str!("fixtures/runtime_thread.vr"),
    ) {
        let invalid = image.find_function_by_name("thread_lifecycle_client.probe_rejections").unwrap();
        let joined = image.find_function_by_name("thread_lifecycle_client.probe_join").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(invalid).unwrap().try_as_i64(), Some(73));
        assert!(matches!(
            vm.execute_function(joined),
            Err(InterpreterError::UnsupportedRuntimeOperation { operation, reason })
                if operation == "pthread_create" && reason.contains("isolated concurrent VM execution")
        ));
    }
}
