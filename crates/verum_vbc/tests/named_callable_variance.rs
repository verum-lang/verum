//! Named function values must justify their specialization before lifecycle
//! or invocation uses the storage type to check the actual producer.
#![cfg(feature = "codegen")]

use verum_common::List;
use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, TypeRef, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::TypeId,
};

fn compile(declaration: &str, slot: &str, body: &str) -> VbcModule {
    let source = format!(
        "module variance;
        {declaration}
        fn probe() -> Int {{
            let held: {slot} = apply;
            {body}
        }}"
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("variance"))
        .compile_module(&ast)
        .unwrap()
}

fn formation(image: &VbcModule) -> List<TypeRef> {
    let producer = image
        .find_function_by_name("variance.apply")
        .expect("named producer");
    let mut pos = 0;
    while pos < image.bytecode.len() {
        let op = verum_vbc::bytecode::decode_instruction(&image.bytecode, &mut pos).unwrap();
        if let Instruction::NewClosure {
            func_id,
            lexical_types,
            ..
        } = op
            && func_id == producer.0
        {
            return lexical_types.into_iter().collect();
        }
    }
    panic!("no formation of the named producer")
}

const APPLY: &str = "fn apply<T>(run: fn() -> T) -> T { run() }";
const SLOT: &str = "async fn(fn() -> Int) -> Int";

fn executes(image: VbcModule, expected: &[TypeRef]) {
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, wire] {
        assert_eq!(formation(&module).as_slice(), expected);
        let entry = module.find_function_by_name("variance.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn synchronous_producer_instantiates_in_an_async_permitting_slot() {
    executes(
        compile(APPLY, SLOT, "held(|| 73)"),
        &[TypeRef::Concrete(TypeId::INT)],
    );
}

#[test]
fn callable_inputs_are_contravariant_and_keep_declaration_order() {
    let module = compile(
        "fn apply<A, B>(run: async fn(A) -> B, item: A) -> B { run(item) }",
        "async fn(fn(Int) -> Bool, Int) -> Bool",
        "if held(|n: Int| n == 42, 42) { 73 } else { 0 }",
    );
    executes(
        module,
        &[
            TypeRef::Concrete(TypeId::INT),
            TypeRef::Concrete(TypeId::BOOL),
        ],
    );
}

#[test]
fn direction_conflicting_equations_and_missing_binders_do_not_produce_witnesses() {
    for (producer, slot, call) in [
        (APPLY, "async fn(async fn() -> Int) -> Int", "held(|| 73)"),
        (
            APPLY,
            "async fn(fn() -> Int) -> Bool",
            "if held(|| 73) { 1 } else { 0 }",
        ),
        (
            "fn apply<T, U>(run: fn() -> T) -> T { run() }",
            SLOT,
            "held(|| 73)",
        ),
        (
            "async fn apply<T>(run: fn() -> T) -> T { run() }",
            "fn(fn() -> Int) -> Int",
            "held(|| 73)",
        ),
    ] {
        let module = compile(producer, slot, call);
        assert!(formation(&module).is_empty(), "{producer} under {slot}");
        let entry = module.find_function_by_name("variance.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        let err = vm.execute_function(entry).unwrap_err();
        assert!(
            err.to_string().contains("incomplete lexical witnesses"),
            "{producer} under {slot}: {err}"
        );
    }
}

#[test]
fn a_complete_but_incompatible_witness_cannot_authorize_a_stored_call() {
    let mut module = compile(APPLY, SLOT, "held(|| 73)");
    let producer = module.find_function_by_name("variance.apply").unwrap();
    assert_eq!(
        formation(&module).as_slice(),
        &[TypeRef::Concrete(TypeId::INT)]
    );
    let mut pos = 0;
    while pos < module.bytecode.len() {
        let start = pos;
        let mut op = verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut pos).unwrap();
        if let Instruction::NewClosure {
            func_id,
            lexical_types,
            ..
        } = &mut op
            && *func_id == producer.0
        {
            lexical_types[0] = TypeRef::Concrete(TypeId::BOOL);
            let mut bytes = Default::default();
            verum_vbc::bytecode::encode_instruction(&op, &mut bytes);
            assert_eq!(bytes.len(), pos - start);
            module.bytecode[start..pos].copy_from_slice(&bytes);
            break;
        }
    }
    let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    assert_eq!(
        formation(&wire).as_slice(),
        &[TypeRef::Concrete(TypeId::BOOL)]
    );
    let entry = wire.find_function_by_name("variance.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(wire.into()).unwrap();
    let error = vm.execute_function(entry).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("does not match the parameter signature"),
        "{error}"
    );
}
