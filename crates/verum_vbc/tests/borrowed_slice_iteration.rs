//! Branching out of a borrowed slice loop keeps every element live in the owner.
#![cfg(feature = "codegen")]
#[path = "fixtures/declared_list.rs"]
mod declared_list;

#[test]
fn observe_elements_on_all_exits_then_drop_the_owning_list_once() {
    let image = declared_list::compile_consumer(include_str!("fixtures/borrowed_slice_iteration.vr"));
    for module in declared_list::source_and_wire(image) {
        let inspect = module.find_function_by_name("borrowed_slice_loop.probe_inspection").unwrap();
        let project = module.find_function_by_name("borrowed_slice_loop.probe_projections").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(inspect).unwrap().try_as_i64(), Some(1));
        assert_eq!(vm.execute_function(project).unwrap().try_as_i64(), Some(1));
    }
}
