#[path = "fixtures/borrowed_temporary_callable.rs"]
mod fixture;

#[test]
fn borrows_keep_temporary_captures_alive_and_retire_them_on_exit() {
    let module = fixture::module();
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for image in [module, wire] {
        let entry = image.find_function_by_name("temporary_callback.main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}
