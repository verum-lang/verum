#![cfg(feature = "codegen")]

#[path = "fixtures/scalar_jvp.rs"]
mod source;

use verum_vbc::{
    deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

#[test]
fn malformed_reverse_operations_leave_the_next_scalar_recording_usable() {
    let cases = r#"
        module reverse_validation;
        fn valid() -> Float {
            let x: Float = 3.0;
            @vbc(GRAD_BEGIN, x);
            let output: Float = x * x;
            let tape: Int = @vbc(GRAD_END, output);
            @vbc(GRAD_BACKWARD, tape, -2.0)
        }
        fn bad_input() { @vbc(GRAD_BEGIN, true); }
        fn open() { @vbc(GRAD_BEGIN, 7.0); }
        fn no_scope() -> Int { @vbc(GRAD_END, 2.0) }
        fn bad_output() -> Int { @vbc(GRAD_BEGIN, 7.0); @vbc(GRAD_END, false) }
        fn nested() { @vbc(GRAD_BEGIN, 7.0); @vbc(GRAD_BEGIN, 2.0); }
        fn bad_seed() -> Float {
            let x: Float = 3.0;
            @vbc(GRAD_BEGIN, x);
            let tape: Int = @vbc(GRAD_END, x);
            @vbc(GRAD_BACKWARD, tape, true)
        }
        fn bad_handle() -> Float { @vbc(GRAD_BACKWARD, 0, 1.0) }
        fn missing_handle() -> Float { @vbc(GRAD_BACKWARD, 777, 1.0) }
    "#;
    let module = source::program(&[("reverse_validation", cases)]);
    let restored = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();

    for module in [module, restored] {
        let valid = module
            .find_function_by_name("reverse_validation.valid")
            .unwrap();
        let checks = [
            ("bad_input", "expected a Float primal"),
            ("open", "left its owning frame"),
            ("no_scope", "matching live reverse scope"),
            ("bad_output", "expected a Float output"),
            ("nested", "require higher-order differentiation"),
            ("bad_seed", "expected a Float cotangent seed"),
            ("bad_handle", "expected a live reverse tape handle"),
            ("missing_handle", "cannot evaluate the recorded pullback"),
        ]
        .map(|(name, message)| {
            let function = module
                .find_function_by_name(&format!("reverse_validation.{name}"))
                .unwrap();
            (function, message)
        });
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        for (function, expected) in checks {
            let error = vm.execute_function(function).unwrap_err();
            assert!(error.to_string().contains(expected), "{error}");
            assert_eq!(
                vm.execute_function(valid).unwrap().try_as_f64(),
                Some(-12.0)
            );
        }
    }
}

#[test]
fn eager_gradient_destinations_match_the_recorded_inputs_and_scope() {
    use verum_vbc::{
        FunctionDescriptor, Instruction, Reg, TypeId, TypeRef, VbcModule,
        bytecode::encode_instructions,
        instruction::{BinaryFloatOp, GradMode},
    };

    let mut image = VbcModule::new("eager_gradients".into());
    for (name, end_scope, destinations) in [
        ("valid", 23, vec![Reg(3), Reg(4)]),
        ("wrong_scope", 24, vec![Reg(3), Reg(4)]),
        ("missing_destination", 23, vec![Reg(3)]),
    ] {
        let mut code = Vec::new();
        encode_instructions(
            &[
                Instruction::LoadF {
                    dst: Reg(0),
                    value: 3.0,
                },
                Instruction::LoadF {
                    dst: Reg(1),
                    value: -5.0,
                },
                Instruction::GradBegin {
                    scope_id: 23,
                    mode: GradMode::Reverse,
                    wrt: vec![Reg(0), Reg(1)],
                },
                Instruction::BinaryF {
                    op: BinaryFloatOp::Mul,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                Instruction::GradEnd {
                    scope_id: end_scope,
                    output: Reg(2),
                    grad_out: Reg(5),
                    grad_regs: destinations,
                },
                Instruction::BinaryF {
                    op: BinaryFloatOp::Sub,
                    dst: Reg(6),
                    a: Reg(4),
                    b: Reg(3),
                },
                Instruction::Ret { value: Reg(6) },
            ],
            &mut code,
        );
        let mut function = FunctionDescriptor::new(image.intern_string(name));
        function.return_type = TypeRef::Concrete(TypeId::F64);
        function.register_count = 7;
        function.bytecode_offset = image.append_bytecode(&code);
        function.bytecode_length = code.len() as u32;
        image.add_function(function);
    }
    image.header.function_table_count = image.functions.len() as u32;

    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for image in [image, wire] {
        let valid = image.find_function_by_name("valid").unwrap();
        let wrong_scope = image.find_function_by_name("wrong_scope").unwrap();
        let missing = image.find_function_by_name("missing_destination").unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        for (invalid, reason) in [
            (wrong_scope, "matching live reverse scope"),
            (missing, "one gradient destination per recorded input"),
        ] {
            let error = vm.execute_function(invalid).unwrap_err();
            assert!(error.to_string().contains(reason), "{error}");
            assert_eq!(vm.execute_function(valid).unwrap().try_as_f64(), Some(8.0));
        }
    }
}
