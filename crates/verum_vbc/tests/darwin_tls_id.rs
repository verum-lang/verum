#![cfg(all(target_os = "macos", feature = "ffi"))]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::interpreter::Interpreter;

#[test]
fn cached_tid_belongs_to_the_current_live_mapping() {
    let src = stdlib_client::module(
        include_str!("fixtures/darwin_tls_id.symbols"),
        include_str!("fixtures/darwin_tls_id.vr"),
    );
    let bytes = verum_vbc::serialize::serialize_module(&src).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for module in [src, wire] {
        let entry = module
            .find_function_by_name("darwin_tls_client.probe_current")
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
