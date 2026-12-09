#[path = "fixtures/dynamic_callable_argument.rs"]
mod fixture;

#[test]
fn callback_arguments_from_storage_keep_their_declared_signature() {
    use fixture::Argument::*;
    for argument in [Valid, Unissued, WrongSignature, Legacy] {
        let image = fixture::program(argument);
        for module in [fixture::wire(&image), image] {
            let entry = module.find_function_by_name("stored_argument.main").unwrap();
            let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
            let result = vm.execute_function(entry);
            match argument {
                Valid | Legacy => assert_eq!(result.unwrap().try_as_i64(), Some(73)),
                Unissued | WrongSignature => assert!(result.is_err(), "{argument:?}: {result:?}"),
            }
        }
    }
}
