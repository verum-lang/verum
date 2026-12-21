//! Context protocol method values and constraint-protocol `using` guards (T2245).
//!
//! Ensures that:
//! - Context protocol method values (`Worker.run`) bind to their declared
//!   callable signature and owner type parameters (never falling through to an
//!   unconstrained `TypeVar::fresh()`).
//! - Converting an unrestricted context protocol method value to a strict
//!   non-Async `fn(...) -> ...` without evidence is rejected, matching plain
//!   `context Worker` declarations.
//! - Matching unrestricted (`async fn`) captures and legitimate `Worker.run()`
//!   invocations remain accepted across local, aliased, generic, and imported
//!   modules.
//! - Plain constraint protocols (`type Plain is protocol { ... }`) are rejected
//!   in `using [...]` clauses instead of auto-registering as contexts.

use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::{FastParser, Parser};
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::infer::TypeChecker;

fn check_source(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("valid Verum grammar");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module)
        .into_iter()
        .map(|e| Text::from(format!("{e:?}")))
        .collect();
    for item in &module.items {
        if let Err(err) = checker.check_item(item) {
            errors.push(Text::from(format!("{err:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}

fn check_two_modules(provider_src: &str, consumer_src: &str) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (name, source) in [("demo.providers", provider_src), ("demo.consumer", consumer_src)] {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let module = FastParser::new()
            .parse_module_str(source, file)
            .expect("valid Verum module");
        let path = ModulePath::from_str(name);
        let exports = extract_exports_from_module(&module, id, &path).expect("exports");
        let mut info = ModuleInfo::new(id, path, module, file, source.into());
        info.exports = exports;
        registry.register(info);
    }

    let consumer_ast = registry
        .get_by_path("demo.consumer")
        .expect("consumer")
        .ast
        .clone();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.consumer");
    checker.set_module_registry_direct(registry);

    let mut errors: List<Text> = checker
        .prepare_module_declarations(&consumer_ast)
        .into_iter()
        .map(|e| Text::from(format!("{e:?}")))
        .collect();
    for item in &consumer_ast.items {
        if let Err(err) = checker.check_item(item) {
            errors.push(Text::from(format!("{err:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}

#[test]
fn context_protocol_method_value_rejects_unproved_non_async_and_accepts_async_and_calls() {
    let rejected = "
        context type Worker is protocol {
            fn run() -> Int;
        };
        fn capture() -> (fn() -> Int) using [Worker] {
            Worker.run
        }
    ";
    let errors = check_source(rejected);
    assert!(
        !errors.is_empty(),
        "context protocol method value without NonAsync evidence must reject strict fn() -> Int"
    );

    let accepted_async = "
        context type Worker is protocol {
            fn run() -> Int;
        };
        fn capture() -> (async fn() -> Int) using [Worker] {
            Worker.run
        }
    ";
    let ok_async = check_source(accepted_async);
    assert!(
        ok_async.is_empty(),
        "matching unrestricted async fn capture must succeed: {ok_async:?}"
    );

    let accepted_call = "
        context type Worker is protocol {
            fn run() -> Int;
        };
        fn invoke() -> Int using [Worker] {
            Worker.run()
        }
    ";
    let ok_call = check_source(accepted_call);
    assert!(
        ok_call.is_empty(),
        "direct context protocol method call must succeed: {ok_call:?}"
    );
}

#[test]
fn generic_and_aliased_context_protocol_method_values_preserve_owner_parameters() {
    let ok_generic = "
        context type Producer<T> is protocol {
            fn next() -> T;
        };
        fn capture() -> (async fn() -> Int) using [Producer<Int>] {
            Producer.next
        }
        fn invoke_alias() -> Int using [p: Producer<Int>] {
            p.next()
        }
    ";
    let ok_errors = check_source(ok_generic);
    assert!(
        ok_errors.is_empty(),
        "generic and aliased context protocol method values should succeed: {ok_errors:?}"
    );

    let wrong_return = "
        context type Producer<T> is protocol {
            fn next() -> T;
        };
        fn capture() -> (async fn() -> Text) using [Producer<Int>] {
            Producer.next
        }
    ";
    let wrong_errors = check_source(wrong_return);
    assert!(
        !wrong_errors.is_empty(),
        "mismatched owner argument return type on context protocol method value must fail"
    );

    let strict_alias = "
        context type Worker is protocol {
            fn run() -> Int;
        };
        fn capture() -> (fn() -> Int) using [Worker as w] {
            w.run
        }
    ";
    let alias_errors = check_source(strict_alias);
    assert!(
        !alias_errors.is_empty(),
        "aliased context protocol method value must also reject unproved strict fn() -> Int"
    );
}

#[test]
fn plain_constraint_protocol_is_rejected_in_using_and_unknown_member_does_not_fabricate_var() {
    let plain_using = "
        type Plain is protocol {
            fn run() -> Int;
        };
        fn bad() -> Int using [Plain] {
            Plain.run()
        }
    ";
    let errors = check_source(plain_using);
    assert!(
        !errors.is_empty(),
        "plain constraint protocol must be rejected in using [...]"
    );

    let unknown_member = "
        context type Worker is protocol {
            fn run() -> Int;
        };
        fn bad() -> Int using [Worker] {
            Worker.ghost
        }
    ";
    let unknown_errors = check_source(unknown_member);
    assert!(
        !unknown_errors.is_empty(),
        "unknown member on context protocol must be rejected instead of fabricating fresh TypeVar"
    );
}

#[test]
fn imported_context_protocol_method_values_match_local_rules() {
    let provider = "
        public context type Worker is protocol {
            fn run() -> Int;
        };
    ";

    let consumer_reject = "
        mount demo.providers.Worker;
        fn capture() -> (fn() -> Int) using [Worker] {
            Worker.run
        }
    ";
    let reject_errors = check_two_modules(provider, consumer_reject);
    assert!(
        !reject_errors.is_empty(),
        "imported context protocol method value must reject strict non-Async conversion"
    );

    let consumer_ok = "
        mount demo.providers.Worker;
        fn capture() -> (async fn() -> Int) using [Worker] {
            Worker.run
        }
        fn invoke() -> Int using [Worker] {
            Worker.run()
        }
    ";
    let ok_errors = check_two_modules(provider, consumer_ok);
    assert!(
        ok_errors.is_empty(),
        "imported context protocol async capture and direct invocation should succeed: {ok_errors:?}"
    );
}
