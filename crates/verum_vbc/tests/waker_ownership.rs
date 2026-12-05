#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter, serialize::serialize_module,
};

#[test]
fn consuming_a_waker_transfers_its_only_release_to_the_callback() {
    let symbols = "mod.vr prelude\n\
        base/mod.vr Clone Drop\n\
        base/protocols.vr Clone Clone#clone Drop Drop#drop\n\
        async/waker.vr RawWakerVTable RawWakerVTable.new RawWaker RawWaker.new Waker Waker.from_raw Waker.wake Waker.wake_by_ref Waker.will_wake Clone@Waker.clone Drop@Waker.drop\n\
        intrinsics/memory.vr forget";
    let image = stdlib_client::module(symbols, include_str!("fixtures/waker_ownership.vr"));
    let restored = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, restored] {
        let entry = module.find_function_by_name("waker_ownership.probe_ownership").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
