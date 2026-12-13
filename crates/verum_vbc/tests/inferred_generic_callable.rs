//! A stored generic producer needs a declaration before its environment
//! and unwind handlers are emitted. Calls cannot invent owner witnesses.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, TypeRef, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module_validated,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::TypeId,
};

const APPLY: &str = "fn apply<T>(run: fn() -> T) -> T { run() }";

fn compile(source: &str) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let ast = Parser::new(source).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("local_values")).compile_module(&ast)
}

fn verify(image: VbcModule, expected: i64) {
    let wire = deserialize_module_validated(&serialize_module(&image).unwrap()).unwrap();
    for module in [image, wire] {
        let entry = module.find_function_by_name("local_values.probe").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(
            vm.execute_function(entry).unwrap().try_as_i64(),
            Some(expected)
        );
    }
}

#[test]
fn a_local_invocation_and_both_exit_paths_share_the_same_specialization() {
    let source = format!(
        "{APPLY}
        fn relay(action: fn() -> Int) -> Int {{
            let saved = apply;
            saved(action)
        }}
        fn probe() -> Int {{ relay(|| 73) }}"
    );
    let image = compile(&source).unwrap();
    let relay = image
        .get_function(image.find_function_by_name("local_values.relay").unwrap())
        .unwrap();
    let target = image.find_function_by_name("local_values.apply").unwrap();
    let start = relay.bytecode_offset as usize;
    let ops = verum_vbc::bytecode::decode_instructions(
        &image.bytecode[start..start + relay.bytecode_length as usize],
    )
    .unwrap();
    let args = ops
        .iter()
        .find_map(|op| match op {
            Instruction::NewClosure {
                func_id,
                lexical_types,
                ..
            } if *func_id == target.0 => Some(lexical_types),
            _ => None,
        })
        .unwrap();
    assert_eq!(args.as_slice(), &[TypeRef::Concrete(TypeId::INT)]);
    let (owner, contract) = ops
        .iter()
        .find_map(|op| match op {
            Instruction::CallClosureTyped {
                closure, type_ref, ..
            } => Some((*closure, type_ref)),
            _ => None,
        })
        .unwrap();
    let signature = image
        .resolve_callable_producer(target, 0, args)
        .unwrap()
        .signature;
    assert_eq!(contract, &signature);
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op,
                Instruction::DropTyped { src, type_ref } if *src == owner && type_ref == contract
            ))
            .count(),
        2
    );
    verify(image, 73);
}

#[test]
fn shadowed_generic_bindings_keep_their_own_call_sites() {
    let source = format!(
        "{APPLY}
        fn relay(amount: fn() -> Int, predicate: fn() -> Bool) -> Int {{
            let saved = apply;
            let total = saved(amount) + saved(amount);
            let saved = apply;
            if saved(predicate) {{ total }} else {{ 0 }}
        }}
        fn probe() -> Int {{ relay(|| 23, || true) }}"
    );
    verify(compile(&source).unwrap(), 46);
}

#[test]
fn conflicting_calls_and_unproved_operands_cannot_specialize_a_generic_local() {
    for (producer, body) in [
        (APPLY, "let saved = apply; saved(predicate); saved(amount)"),
        (
            APPLY,
            "let saved = apply; let amount = delayed; saved(amount)",
        ),
        (APPLY, "let saved = apply; saved(delayed)"),
        (
            "fn apply<T, Extra>(run: fn() -> T) -> T { run() }",
            "let saved = apply; saved(amount)",
        ),
    ] {
        let source = format!("{producer}
            fn relay(amount: fn() -> Int, predicate: fn() -> Bool, delayed: async fn() -> Int) -> Int {{
                {body}
            }}");
        let error = compile(&source).unwrap_err().to_string();
        assert!(
            error.contains("complete declaration and binding inventory"),
            "{body}: {error}"
        );
    }
}
