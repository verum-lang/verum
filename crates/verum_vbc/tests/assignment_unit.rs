//! Assignment is a store whose expression result is Unit.
#![cfg(feature = "codegen")]

use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};
use verum_vbc::{
    Instruction,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    value::Value,
};

fn inspect(source: &str, verify: impl FnOnce(&[&TypeError])) -> verum_ast::Module {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("pipes");
    checker.set_current_cog("pipes");
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(
        ast.items
            .iter()
            .filter_map(|item| checker.check_item(item).err()),
    );
    errors.extend(checker.take_deferred_errors());
    let found: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    verify(found.as_slice());
    ast
}

fn run(source: &str, verify: impl Fn(Value, &[Instruction])) {
    let ast = inspect(source, |found| {
        assert!(found.is_empty(), "{source}: {found:?}")
    });
    let module = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    for image in [module, wire] {
        let id = image.find_function_by_name("pipes.run").unwrap();
        let entry = image.get_function(id).unwrap();
        let start = entry.bytecode_offset as usize;
        let code =
            decode_instructions(&image.bytecode[start..start + entry.bytecode_length as usize])
                .unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        verify(vm.execute_function(id).unwrap(), &code);
    }
}

#[test]
fn assignment_arguments_carry_unit_through_both_call_forms() {
    for body in ["identity(value = 3)", "(value = 3) |> identity"] {
        let source = format!(
            "module pipes; fn identity(x: ()) -> () {{ x }}
            fn run() -> () {{ let mut value = 0; {body} }}"
        );
        run(&source, |result, code| {
            assert!(result.is_unit(), "{body}: {code:?}")
        });

        let invalid = source.replace(
            "identity(x: ()) -> () { x }",
            "identity(x: Int) -> () { () }",
        );
        inspect(&invalid, |found| {
            assert!(
                matches!(found, [TypeError::Mismatch { expected, actual, .. }]
                if expected == "Int" && actual == "Unit"),
                "{body}: {found:?}"
            );
        });
    }
}

#[test]
fn stores_in_tail_and_argument_position_return_unit() {
    for body in [
        "let mut value = 0; value = 4",
        "let mut value = 3; identity(value += 4)",
        "let mut c = Cell { value: 1 }; identity(c.value = 3)",
        "let mut a = 1; let mut b = 2; identity((a, b) = (7, 8))",
    ] {
        let source = format!(
            "module pipes; type Cell is {{ value: Int }};
            fn identity(x: ()) -> () {{ x }} fn run() -> () {{ {body} }}"
        );
        run(&source, |result, code| {
            assert!(result.is_unit(), "{body}: {code:?}")
        });
    }
}

#[test]
fn fixed_array_assignment_respects_reference_access_under_both_jit_policies() {
    use verum_vbc::{
        interpreter::{InterpreterConfig, InterpreterImage},
        jit::JitPolicy,
        serialize::serialize_interpreter_cache,
        typed_facts::TypedExecutionFacts,
    };

    let source = r#"
        module pipes;
        fn change(values: &mut [Int; 3], i: Int) { values[i] = values[i] + 5; }
        fn read(values: &[Int; 3]) -> Int {
            values[0] * 10000 + values[1] * 100 + values[2]
        }
        fn run() -> Int {
            let mut data: [Int; 3] = [11, 37, 99];
            change(&mut data, 1);
            read(&data)
        }
    "#;
    let ast = inspect(source, |found| assert!(found.is_empty(), "{found:?}"));
    // Change both the parameter and the caller's borrow so the store itself is refused.
    inspect(&source.replace("&mut ", "&"), |found| {
        assert!(
            found
                .iter()
                .any(|e| matches!(e, TypeError::SharedReferenceWrite { .. })),
            "{found:?}"
        );
    });

    let mut module = VbcCodegen::with_config(CodegenConfig::new("pipes").with_strict_codegen())
        .compile_module(&ast)
        .unwrap();
    let body = |name| {
        let id = module.find_function_by_name(name).unwrap();
        let desc = module.get_function(id).unwrap();
        let start = desc.bytecode_offset as usize;
        decode_instructions(&module.bytecode[start..start + desc.bytecode_length as usize]).unwrap()
    };
    let change = body("pipes.change");
    let read = body("pipes.read");
    assert!(
        change
            .iter()
            .any(|op| matches!(op, Instruction::GetE { .. }))
    );
    assert!(
        change
            .iter()
            .any(|op| matches!(op, Instruction::SetE { .. }))
    );
    assert!(read.iter().any(|op| matches!(op, Instruction::GetE { .. })));

    let id = module.find_function_by_name("pipes.run").unwrap();
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let wire = serialize_interpreter_cache(&mut module).unwrap();
    for jit_policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut image = InterpreterImage::decode_cache(wire.as_slice()).unwrap();
        image.prepare_dispatch();
        let mut vm = image
            .instantiate(InterpreterConfig {
                jit_policy,
                timeout_ms: 0,
                max_instructions: 0,
                ..Default::default()
            })
            .unwrap();
        // Cache installation checks policy. Cold calls can still take the interpreter path.
        assert_eq!(
            vm.state.baseline_jit().is_some(),
            jit_policy == JitPolicy::AllowNative
        );
        let result = vm.execute_function(id).unwrap();
        assert_eq!(result.try_as_i64(), Some(114_299), "{jit_policy:?}");
    }
}

#[test]
fn following_argument_observes_exactly_one_update() {
    run(
        "module pipes; fn observe(x: (), y: Int) -> Int { y }
        fn run() -> Int { let mut value = 3; observe(value += 4, value) }",
        |result, _| assert_eq!(result.try_as_i64(), Some(7)),
    );
}

#[test]
fn discarded_stores_emit_no_unit_inside_the_loop() {
    run(
        "module pipes; fn run() -> Int {
            let mut value = 3;
            let mut i = 0;
            while i < 5 { value = value + 2; i += 1; }
            value
        }",
        |result, code| {
            assert_eq!(result.try_as_i64(), Some(13));
            let back = code
                .iter()
                .position(|op| matches!(op, Instruction::Jmp { offset } if *offset < 0))
                .unwrap();
            assert!(
                !code[..back]
                    .iter()
                    .any(|op| matches!(op, Instruction::LoadUnit { .. })),
                "{code:?}"
            );
            // The baseline includes the loop's own Unit after the back edge.
            assert!(code.len() <= 18, "{code:?}");
        },
    );
}
