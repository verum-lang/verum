#![cfg(all(target_os = "macos", feature = "ffi"))]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::interpreter::Interpreter;

#[test]
fn borrowed_and_native_records_keep_their_contents_across_forwarding() {
    let source = stdlib_client::module(
        "base/result.vr Result",
        include_str!("fixtures/foreign_record_inputs.vr"),
    );
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    for image in [source, wire] {
        let entry = image.find_function_by_name("foreign_pair.probe_pair").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
