//! A consuming array loop transfers each initialized owner exactly once.
#![cfg(feature = "codegen")]
#[path = "fixtures/declared_list.rs"]
mod declared_list;

#[test]
fn consumption_and_every_loop_exit_preserve_one_drop_per_owned_slot() {
    let image = declared_list::compile_consumer(include_str!("fixtures/consuming_array_iteration.vr"));
    for module in declared_list::source_and_wire(image) {
        let entry = module.find_function_by_name("owned_array_loop.probe").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
