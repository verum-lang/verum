//! A request travels through the public builder, the deadline layer and the selected handler.
#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::{deserialize::deserialize_module_validated, interpreter::Interpreter, serialize::serialize_module};

#[test]
fn middleware_joins_requests_and_preserves_http_results() {
    let source = stdlib_client::module(
        include_str!("fixtures/weft_timeout.symbols"),
        include_str!("fixtures/weft_timeout.vr"),
    );
    let wire = deserialize_module_validated(&serialize_module(&source).unwrap()).unwrap();
    for (layer, image) in [("source", source), ("wire", wire)] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (name, expected) in [
            ("probe_prompt", 73), ("probe_error", 73), ("probe_domain", 73),
            ("probe_zero", 73), ("probe_negative", 73), ("probe_slow", 73),
            ("borrowed_ready", 209), ("borrowed_slow", 73),
        ] {
            let entry = vm.state.module.find_function_by_name(&format!("application.weft_deadline.{name}")).unwrap();
            let result = vm.execute_function(entry).unwrap_or_else(|error| panic!("{layer} {name}: {error}"));
            assert_eq!(result.try_as_i64(), Some(expected), "{layer} {name}");
        }
    }
}
