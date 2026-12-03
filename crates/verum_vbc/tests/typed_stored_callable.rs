//! T3467: an indirect call checks the actual formation through mutable storage.
#![cfg(feature = "codegen")]
#[path = "fixtures/stored_callable.rs"]
mod fixture;
use fixture::{Change, program, wire};
use verum_vbc::{VbcModule, interpreter::Interpreter};

fn run(module: VbcModule) -> Result<i64, String> {
    let entry = module.find_function_by_name("stored.main").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    vm.run_global_ctors().unwrap();
    vm.execute_function(entry)
        .map(|value| value.as_i64())
        .map_err(|error| error.to_string())
}

#[test]
fn changing_a_stored_callback_selects_the_current_producer() {
    let module = program(Change::None);
    for image in [wire(&module), module] {
        assert_eq!(run(image).unwrap(), 73);
    }
}

#[test]
fn equal_arity_does_not_authorize_a_different_parameter_or_result() {
    for change in [Change::WrongParameter, Change::WrongResult] {
        let module = program(change);
        for image in [wire(&module), module] {
            let error = run(image).unwrap_err();
            assert!(
                error.contains("does not match the parameter signature"),
                "{error}"
            );
        }
    }
}

#[test]
fn old_calls_still_run_and_new_contracts_require_their_version_and_arity() {
    use verum_vbc::instruction::ExtendedSubOpcode;
    assert_eq!(
        ExtendedSubOpcode::from_byte(0x18),
        Some(ExtendedSubOpcode::CallClosureTyped)
    );
    let mut old = program(Change::Legacy);
    old.header.version_minor = 76;
    assert_eq!(run(wire(&old)).unwrap(), 73);
    let mut too_old = program(Change::None);
    too_old.header.version_minor = 76;
    for image in [too_old, program(Change::WrongArity)] {
        let errors = verum_vbc::validate::validate_module(&image).unwrap_err();
        assert!(format!("{errors:?}").contains("closed signature of the declared arity"));
    }
}

#[test]
fn generic_field_calls_check_the_current_producer_in_the_callers_scope() {
    use verum_vbc::{Instruction, TypeRef, types::TypeParamId};
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::validate::validate_module;

    let original = fixture::generic_field_program();
    for image in [wire(&original), original.clone()] {
        assert_eq!(run(image).unwrap(), 73);
    }

    let mut previous = original.clone();
    previous.header.version_minor = 97;
    assert!(validate_module(&previous).unwrap_err().to_string().contains("VBC 2.98"));

    for undeclared in [false, true] {
        let mut image = original.clone();
        let id = image.find_function_by_name("stored.invoke").unwrap();
        let function = &mut image.functions[id.0 as usize];
        let body = function.instructions.as_mut().unwrap();
        let signature = body.iter_mut().find_map(|op| match op {
            Instruction::CallClosureTyped { type_ref, .. } => Some(type_ref),
            _ => None,
        }).expect("the generic field carries its declared signature");
        let TypeRef::Function { params, return_type, .. } = signature else { panic!("callable field") };
        assert_eq!(params.as_slice(), &[TypeRef::Generic(function.type_params[0].id)]);
        assert_eq!(**return_type, TypeRef::Generic(function.type_params[1].id));
        **return_type = if undeclared { TypeRef::Generic(TypeParamId(31)) } else { params[0].clone() };

        let mut bytes = Default::default();
        encode_instructions_with_fixup(body, &mut bytes);
        function.bytecode_offset = image.bytecode.len() as u32;
        function.bytecode_length = bytes.len() as u32;
        image.bytecode.extend_from_slice(&bytes);
        if undeclared {
            let error = validate_module(&image).unwrap_err();
            assert!(format!("{error:?}").contains("InvalidTypeParamId(31)"), "{error:?}");
        } else {
            let error = run(wire(&image)).unwrap_err();
            assert!(error.contains("does not match the parameter signature"), "{error}");
        }
    }
}

#[test]
fn records_copy_only_live_owning_callable_formations() {
    use fixture::NestedFormation::*;
    for change in [Valid, WrongInput, WrongOutput, Unissued, Borrowed] {
        let module = fixture::nested_program(change);
        for image in [wire(&module), module] {
            let actual = run(image);
            if matches!(change, Valid) {
                assert_eq!(actual.unwrap(), 73);
            } else {
                assert!(actual.is_err(), "{change:?} returned {actual:?}");
            }
        }
    }
}
