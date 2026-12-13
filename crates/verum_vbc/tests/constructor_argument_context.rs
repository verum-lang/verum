//! A direct call can complete only the open parameters of a local sum constructor.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    Instruction, VbcModule,
    bytecode::decode_instructions,
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::Interpreter,
    types::{TypeId, TypeRef},
};

const DECLARATIONS: &str = r#"
    module demand;
    type Token<T> is Blank | Entry(T);
    type Wrap<T> is Present(T) | Absent;
    fn inspect(value: Wrap<Token<Int>>) -> Int {
        match value {
            Wrap.Present(inner) => match inner {
                Token.Blank => 73,
                Token.Entry(n) => n,
            },
            Wrap.Absent => 1,
        }
    }
    fn truth(value: Wrap<Token<Bool>>) -> Bool { true }
"#;

fn build(client: &str) -> Result<VbcModule, verum_common::Text> {
    let text = format!("{DECLARATIONS}\n{client}");
    let ast = Parser::new(&text).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("demand").with_strict_codegen())
        .compile_module(&ast)
        .map_err(|error| error.to_string().into())
}

#[test]
fn a_declared_operand_completes_the_nested_constructor_before_copying() {
    let module = build(
        r#"
        fn probe() -> Int {
            let item = Wrap.Present(Token.Blank);
            let first = inspect(item);
            if first != 73 { return 1; }
            inspect(item)
        }"#,
    )
    .unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let id = image.find_function_by_name("demand.probe").unwrap();
        let f = image.get_function(id).unwrap();
        let pc = f.bytecode_offset as usize;
        let code =
            decode_instructions(&image.bytecode[pc..pc + f.bytecode_length as usize]).unwrap();
        let callee = image
            .get_function(image.find_function_by_name("demand.inspect").unwrap())
            .unwrap();
        let expected = &callee.params[0].type_ref;
        let TypeRef::Instantiated { args, .. } = expected else {
            panic!("{expected:?}")
        };
        assert!(
            matches!(&args[..], [TypeRef::Instantiated { args, .. }] if args.as_slice() == [TypeRef::Concrete(TypeId::INT)])
        );
        assert_eq!(code.iter().filter(|op| matches!(op, Instruction::CloneTyped { type_ref, .. } if type_ref == expected)).count(), 2);
        assert!(code.iter().any(
            |op| matches!(op, Instruction::DropTyped { type_ref, .. } if type_ref == expected)
        ));
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        assert_eq!(vm.execute_function(id).unwrap().as_i64(), 73);
    }
}

#[test]
fn inconsistent_demands_cannot_manufacture_a_copy_type() {
    let error = build(
        r#"
        fn conflict() -> Bool {
            let item = Wrap.Present(Token.Blank);
            let first = inspect(item);
            truth(item)
        }"#,
    )
    .unwrap_err();
    assert!(
        error.contains("call argument") && error.contains("retained source type"),
        "{error}"
    );
}

#[test]
fn contexts_never_cross_an_unrelated_variant_owner() {
    for init in ["Other.Present(Token.Blank)", "Wrap.Present(Other.Blank)"] {
        let client = format!(
            r#"
            type Other<T> is Present(T) | Blank;
            fn conflict() -> Int {{
                let item = {init};
                inspect(item)
            }}"#
        );
        let error = build(&client).unwrap_err();
        assert!(
            error.contains("call argument") && error.contains("retained source type"),
            "{init} {error}"
        );
    }
}

#[test]
fn rebinding_the_local_keeps_each_instantiation_separate() {
    let module = build(
        r#"
        fn probe() -> Int {
            let item = Wrap.Present(Token.Blank);
            let first = inspect(item);
            let item = Wrap.Present(Token.Blank);
            if truth(item) { first } else { 4 }
        }"#,
    )
    .unwrap();
    let id = module.find_function_by_name("demand.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(id).unwrap().as_i64(), 73);
}

#[test]
fn a_result_cannot_override_an_incompatible_use() {
    let error = build(
        r#"
        fn conflict() -> Wrap<Token<Int>> {
            let item = Wrap.Present(Token.Blank);
            let first = truth(item);
            item
        }"#,
    )
    .unwrap_err();
    assert!(
        error.contains("call argument") && error.contains("retained source type"),
        "{error}"
    );
}

#[test]
fn a_local_callee_shadows_the_module_parameter() {
    let error = build(
        r#"
        fn conflict() -> Int {
            let inspect = |n: Int| n;
            let item = Wrap.Present(Token.Blank);
            inspect(item)
        }"#,
    )
    .unwrap_err();
    assert!(
        error.contains("call argument") && error.contains("retained source type"),
        "{error}"
    );
}

#[test]
fn a_selected_function_can_still_infer_its_own_result() {
    let module = build(
        r#"
        fn blank<T>() -> Wrap<Token<T>> { Wrap.Absent }
        fn relay() -> Wrap<Token<Int>> {
            let item = blank();
            let first = inspect(item);
            item
        }
        fn probe() -> Int { inspect(relay()) }
        "#,
    )
    .unwrap();
    let id = module.find_function_by_name("demand.probe").unwrap();
    let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
    assert_eq!(vm.execute_function(id).unwrap().as_i64(), 1);
}
