//! T1533: explicit method arguments determine the result's declared layout.
#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::{
    bytecode::decode_instruction,
    codegen::{CodegenConfig, VbcCodegen},
    instruction::Instruction,
    module::VbcModule,
};

const SOURCE: &str = r#"
type Left is { value: Int, padding: Int };
type Right is { padding: Int, value: Int };
type Factory<Item> is { value: Item };
type FromFactory<F> is protocol { fn from_factory(source: F) -> Self; };
implement FromFactory<Factory<Int>> for Left {
    fn from_factory(source: Factory<Int>) -> Self { Left { value: source.value, padding: 99 } }
}
implement FromFactory<Factory<Int>> for Right {
    fn from_factory(source: Factory<Int>) -> Self { Right { padding: 99, value: source.value } }
}
implement Left {
    fn answer(&self) -> Int { self.value }
}
implement Right {
    fn answer(&self) -> Int { self.value }
}
implement<Item> Factory<Item> {
    fn build<Output: FromFactory<Self>>(self) -> Output { Output.from_factory(self) }
    fn shadow<Item: FromFactory<Self>>(self) -> Item { Item.from_factory(self) }
}
"#;

fn compile_source(source: &str) -> verum_vbc::codegen::CodegenResult<VbcModule> {
    let ast = Parser::new(source).parse_module().expect("parse");
    VbcCodegen::with_config(CodegenConfig::new("explicit_result")).compile_module(&ast)
}

fn compile(body: &str) -> VbcModule {
    compile_source(&format!("{SOURCE}\nfn probe() -> Int {{ {body} }}")).expect("compile")
}

// The method parameter can hide the name of the factory parameter. Self
// denotes the complete input in both declarations, including under shadowing.
fn assert_missing_bound(parameter: &str) {
    let source = SOURCE.replace(&format!("{parameter}: FromFactory<Self>"), parameter);
    let error = compile_source(&source).expect_err("static argument lacks a declaration");
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
            if message == "owned parameter requires a complete declaration and binding inventory"),
        "{error}"
    );
    let span = error.span.expect("static application span");
    assert_eq!(
        &source[span.start as usize..span.end as usize],
        format!("{parameter}.from_factory(self)")
    );
}

fn assert_layout(body: &str, index: u32) {
    let module = compile(body);
    let function = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .is_some_and(|name| name.ends_with(".probe"))
        })
        .expect("qualified probe");
    let mut pc = function.bytecode_offset as usize;
    let end = pc + function.bytecode_length as usize;
    let mut indices = Vec::new();
    while pc < end {
        if let Instruction::GetF { field_idx, .. } =
            decode_instruction(&module.bytecode, &mut pc).unwrap()
        {
            indices.push(field_idx);
        }
    }
    assert_eq!(indices, vec![index], "wrong field owner in {body}");
    let id = function.id;
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(id)
        .expect("execute");
    assert_eq!(value.as_i64(), 7);
}

#[test]
fn explicit_result_selects_each_declared_field_layout() {
    assert_missing_bound("Output");
    for (name, index) in [("Left", 0), ("Right", 1)] {
        assert_layout(
            &format!("let f: Factory<Int> = Factory {{ value: 7 }}; f.build<{name}>().value"),
            index,
        );
    }
}

#[test]
fn shadowed_method_parameter_selects_each_declared_field_layout() {
    assert_missing_bound("Item");
    for (name, index) in [("Left", 0), ("Right", 1)] {
        assert_layout(
            &format!("let f: Factory<Int> = Factory {{ value: 7 }}; f.shadow<{name}>().value"),
            index,
        );
    }
}

#[test]
fn explicit_result_identity_survives_an_unannotated_binding() {
    for (name, index) in [("Left", 0), ("Right", 1)] {
        assert_layout(
            &format!(
                "let f: Factory<Int> = Factory {{ value: 7 }}; let result = f.build<{name}>(); result.value"
            ),
            index,
        );
    }
}

#[test]
fn explicit_result_selects_the_following_method_owner() {
    for method in ["build", "shadow"] {
        for name in ["Left", "Right"] {
            let module = compile(&format!(
                "let f: Factory<Int> = Factory {{ value: 7 }}; f.{method}<{name}>().answer()"
            ));
            let function = module
                .functions
                .iter()
                .find(|f| {
                    module
                        .get_string(f.name)
                        .is_some_and(|name| name.ends_with(".probe"))
                })
                .expect("probe");
            let mut pc = function.bytecode_offset as usize;
            let end = pc + function.bytecode_length as usize;
            let mut called = Vec::new();
            while pc < end {
                let name = match decode_instruction(&module.bytecode, &mut pc).unwrap() {
                    Instruction::Call { func_id, .. } | Instruction::CallG { func_id, .. } => {
                        module.get_string(module.functions[func_id as usize].name)
                    }
                    Instruction::CallM { method_id, .. } => {
                        module.get_string(verum_vbc::types::StringId(method_id))
                    }
                    _ => None,
                };
                if let Some(name) = name {
                    called.push(name.to_owned());
                }
            }
            assert!(
                called
                    .iter()
                    .any(|callee| callee.ends_with(&format!("{name}.answer"))),
                "{method}<{name}>: {called:?}"
            );
            let entry = function.id;
            let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
                .execute_function(entry)
                .expect("execute selected answer method");
            assert_eq!(value.as_i64(), 7, "{method}<{name}>");
        }
    }
}
