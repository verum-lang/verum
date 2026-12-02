use verum_fast_parser::Parser;
use verum_vbc::{codegen::VbcCodegen, interpreter::{Interpreter, InterpreterError}};

#[path = "fixtures/worker_callable.rs"]
mod worker_callable;

#[test]
fn inspecting_direct_and_forwarded_callbacks_never_invokes_them() {
    let module = worker_callable::module();
    let restored = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&module).unwrap(),
    ).unwrap();
    for image in [module, restored] {
        for declaration in &image.functions {
            if declaration.intrinsic_name.and_then(|id| image.get_string(id))
                == Some(verum_vbc::intrinsics::registry::CALLABLE_ENVIRONMENT_QUERY) {
                assert!(verum_vbc::intrinsics::registry::accepts_callable_environment_query(declaration),
                    "ABI {:?}, semantic {:?}", declaration.params, declaration.semantic_parameter_types());
            }
        }
        let entry = image.find_function_by_name("worker_callback.main").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn only_a_declared_shared_borrow_can_authorize_inspection() {
    for source in worker_callable::INVALID_QUERIES {
        let parsed = Parser::new(source).parse_module().unwrap();
        let module = VbcCodegen::new().compile_module(&parsed).unwrap();
        let restored = verum_vbc::deserialize::deserialize_module_validated(
            &verum_vbc::serialize::serialize_module(&module).unwrap(),
        ).unwrap();
        for image in [module, restored] {
            let entry = image.find_function_by_name("main").unwrap();
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            let result = vm.execute_function(entry);
            assert!(matches!(result, Err(InterpreterError::InvalidBytecode { message, .. })
                if message.contains("requires an immutable borrow of a synchronous function and a Bool result")), "{source}");
        }
    }
}
