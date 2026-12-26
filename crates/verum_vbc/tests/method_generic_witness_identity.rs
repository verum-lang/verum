#![cfg(feature = "codegen")]

use verum_fast_parser::Parser;
use verum_vbc::bytecode::decode_instruction;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};
use verum_vbc::instruction::Instruction;
use verum_vbc::types::TypeRef;

#[test]
fn explicit_method_generic_argument_reaches_its_declared_slot() {
    let source = r#"
type Answer is { value: Int };
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> {
    fn build<Output: FromValue<Item>>(self) -> Output { Output.from_value(self.value) }
}
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    let result = factory.build<Answer>();
    result.value
}
"#;
    let module = compile_factory(source, ": FromValue<Item>", "Output.from_value(self.value)");
    let answer = module
        .types
        .iter()
        .find(|t| {
            module
                .get_string(t.name)
                .is_some_and(|n| n == "Answer" || n.ends_with(".Answer"))
        })
        .expect("Answer")
        .id;
    let mut calls = Vec::new();
    for function in &module.functions {
        let mut pc = function.bytecode_offset as usize;
        let end = pc + function.bytecode_length as usize;
        while pc < end {
            match decode_instruction(&module.bytecode, &mut pc).expect("instruction") {
                Instruction::CallG {
                    func_id, type_args, ..
                } => {
                    let name = module
                        .get_string(module.functions[func_id as usize].name)
                        .unwrap();
                    if name.ends_with("Factory.build") {
                        calls.push(type_args);
                    }
                }
                _ => {}
            }
        }
    }
    assert_eq!(calls.len(), 1, "generic call missing: {calls:?}");
    assert_eq!(
        calls[0].get(1),
        Some(&TypeRef::Concrete(answer)),
        "explicit Output is slot 1 after impl Item: {calls:?}"
    );
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).unwrap().ends_with("probe"))
        .unwrap()
        .id;
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .expect("execute explicit method type");
    assert_eq!(value.as_i64(), 7);
}

fn compile_checked(source: &str) -> verum_vbc::codegen::CodegenResult<verum_vbc::VbcModule> {
    let ast = Parser::new(source).parse_module().expect("parse");
    VbcCodegen::with_config(CodegenConfig::new("method_witness_pins")).compile_module(&ast)
}

fn compile(source: &str) -> verum_vbc::VbcModule {
    compile_checked(source).expect("compile")
}

// The output type names the producer, but only its bound declares ownership
// of the input. Keep the concrete implementation in the negative control.
fn compile_factory(source: &str, bound: &str, application: &str) -> verum_vbc::VbcModule {
    let protocol = "type FromValue<T> is protocol { fn from_value(value: T) -> Self; };";
    let source = format!("{protocol}\n{source}");
    let unbound = source.replacen(bound, "", 1);
    let error = compile_checked(&unbound).expect_err("missing static parameter declaration");
    assert!(
        matches!(&error.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
            if message == "owned parameter requires a complete declaration and binding inventory"),
        "{error}"
    );
    let span = error.span.expect("static application span");
    assert_eq!(
        &unbound[span.start as usize..span.end as usize],
        application
    );
    compile(&source)
}

fn call(module: &verum_vbc::module::VbcModule, suffix: &str) -> Vec<TypeRef> {
    for f in &module.functions {
        let mut pc = f.bytecode_offset as usize;
        let end = pc + f.bytecode_length as usize;
        while pc < end {
            if let Instruction::CallG {
                func_id, type_args, ..
            } = decode_instruction(&module.bytecode, &mut pc).unwrap()
            {
                if module
                    .get_string(module.functions[func_id as usize].name)
                    .unwrap()
                    .ends_with(suffix)
                {
                    return type_args;
                }
            }
        }
    }
    panic!("missing CallG {suffix}");
}

fn type_id(module: &verum_vbc::module::VbcModule, name: &str) -> verum_vbc::types::TypeId {
    module
        .types
        .iter()
        .find(|t| {
            module
                .get_string(t.name)
                .is_some_and(|n| n == name || n.ends_with(&format!(".{name}")))
        })
        .unwrap()
        .id
}

#[test]
fn inferred_factory_results_carry_their_own_receiver_witnesses() {
    let module = compile(
        r#"
type Cell<Item> is { value: Item };
implement<Item> Cell<Item> {
    fn make(value: Item) -> Cell<Item> { Cell { value } }
    fn first(&self) -> Item { self.value }
    fn second(&self) -> Item { self.value }
}
fn probe() -> Int {
    let number = Cell.make(25);
    let flag = Cell.make(true);
    if flag.second() { number.first() } else { 0 }
}
"#,
    );
    use verum_vbc::types::TypeId;
    assert_eq!(
        call(&module, "Cell.first"),
        [TypeRef::Concrete(TypeId::INT)]
    );
    assert_eq!(
        call(&module, "Cell.second"),
        [TypeRef::Concrete(TypeId::BOOL)]
    );
}

#[test]
fn partial_explicit_arguments_leave_later_method_parameters_inferred() {
    let module = compile_factory(
        r#"
type Answer is { value: Int };
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> {
    fn build<Output: FromValue<Item>, Other>(self, other: Other) -> Output { Output.from_value(self.value) }
}
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    factory.build<Answer>("unused").value
}
"#,
        ": FromValue<Item>",
        "Output.from_value(self.value)",
    );
    let args = call(&module, "Factory.build");
    assert_eq!(
        args,
        vec![
            TypeRef::Concrete(verum_vbc::types::TypeId::INT),
            TypeRef::Concrete(type_id(&module, "Answer")),
            TypeRef::Concrete(verum_vbc::types::TypeId::TEXT)
        ]
    );
}

#[test]
fn nested_explicit_hole_uses_full_let_annotation() {
    let module = compile(
        r#"
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Output>(self) -> Output { Output.default() } }
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    let result: List<Maybe<Int>> = { factory.build<List<_>>() };
    7
}
"#,
    );
    let args = call(&module, "Factory.build");
    let TypeRef::Instantiated { base, args: inner } = &args[1] else {
        panic!("full result lost: {args:?}")
    };
    assert_eq!(*base, verum_vbc::types::TypeId::LIST);
    let TypeRef::Instantiated { args: nested, .. } = &inner[0] else {
        panic!("nested result lost: {args:?}")
    };
    assert_eq!(nested, &[TypeRef::Concrete(verum_vbc::types::TypeId::INT)]);
}

#[test]
fn unresolved_nested_hole_never_inherits_unrelated_outer_return() {
    let source = r#"
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Output>(self) -> Output { Output.default() } }
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    let result = factory.build<List<_>>();
    7
}
"#;
    let ast = Parser::new(source)
        .parse_module()
        .expect("negative grammar");
    let error = VbcCodegen::with_config(CodegenConfig::new("method_witness_pins"))
        .compile_module(&ast)
        .expect_err("an unbound explicit type hole cannot become a runtime witness");
    assert!(
        matches!(error.kind, verum_vbc::codegen::CodegenErrorKind::TypeInference(ref message)
        if message.contains("explicit structural type requires a declared type")),
        "{error:?}"
    );
}

#[test]
fn method_shadow_slot_does_not_overwrite_parent_parameter() {
    let module = compile_factory(
        r#"
type Answer is { value: Int };
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Item: FromValue<Int>>(self) -> Item { Item.from_value(7) } }
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    factory.build<Answer>().value
}
"#,
        ": FromValue<Int>",
        "Item.from_value(7)",
    );
    let application = TypeRef::instantiated(
        type_id(&module, "FromValue"),
        [TypeRef::Concrete(verum_vbc::types::TypeId::INT)],
    );
    assert_shadow_witness(module, Some(application));

    // A nullary producer has no owned argument. It still takes the unbound
    // LoadT path, with the same method slot as the declared protocol call.
    let module = compile(
        r#"
type Answer is { value: Int };
implement Answer { fn from_value() -> Answer { Answer { value: 7 } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Item>(self) -> Item { Item.from_value() } }
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    factory.build<Answer>().value
}
"#,
    );
    assert_shadow_witness(module, None);
}

fn assert_shadow_witness(module: verum_vbc::VbcModule, application: Option<TypeRef>) {
    let descriptor = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .unwrap()
                .ends_with("Factory.build")
        })
        .unwrap();
    assert_eq!(
        descriptor.explicit_type_param_ids,
        vec![Some(verum_vbc::types::TypeParamId(0x8000))]
    );
    let args = call(&module, "Factory.build");
    assert_eq!(args[0], TypeRef::Concrete(verum_vbc::types::TypeId::INT));
    assert_eq!(args.len(), 2, "shadow witness must stay compact");
    assert_eq!(args[1], TypeRef::Concrete(type_id(&module, "Answer")));

    let mut pc = descriptor.bytecode_offset as usize;
    let end = pc + descriptor.bytecode_length as usize;
    let mut loaded_params = vec![];
    while pc < end {
        match decode_instruction(&module.bytecode, &mut pc).unwrap() {
            Instruction::LoadT { type_ref, .. } => loaded_params.push((type_ref, None)),
            Instruction::BindProtocolReceiver {
                receiver,
                application,
            } => {
                loaded_params.push((receiver, Some(application)));
            }
            _ => {}
        }
    }
    assert_eq!(
        loaded_params,
        [(
            TypeRef::Generic(verum_vbc::types::TypeParamId(0x8000)),
            application
        )]
    );
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).unwrap().ends_with("probe"))
        .unwrap()
        .id;
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .expect("execute method shadow type");
    assert_eq!(value.as_i64(), 7);
}

#[test]
fn forward_declared_method_carries_explicit_slot_before_body_compilation() {
    let module = compile_factory(
        r#"
type Answer is { value: Int };
type Factory<Item> is { value: Item };
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    factory.build<Answer>().value
}
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
implement<Item> Factory<Item> { fn build<Output: FromValue<Item>>(self) -> Output { Output.from_value(self.value) } }
"#,
        ": FromValue<Item>",
        "Output.from_value(self.value)",
    );
    assert_eq!(
        call(&module, "Factory.build")[1],
        TypeRef::Concrete(type_id(&module, "Answer"))
    );
}

#[test]
fn explicit_caller_generic_remains_a_caller_witness() {
    let module = compile(
        r#"
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Output>(self) -> Output { Output.default() } }
fn probe<Caller>(factory: Factory<Int>) -> Caller { factory.build<Caller>() }
"#,
    );
    assert_eq!(
        call(&module, "Factory.build")[1],
        TypeRef::Generic(verum_vbc::types::TypeParamId(0))
    );
}

#[test]
fn declaration_slots_survive_wire_and_archive_member_roundtrip() {
    use verum_vbc::types::TypeParamId;
    let mut module = compile("fn probe() -> Int { 7 }");
    module.functions[0].explicit_type_param_ids =
        vec![Some(TypeParamId(3)), None, Some(TypeParamId(0x8000))];
    for encoded in [
        verum_vbc::serialize::serialize_module(&module).unwrap(),
        verum_vbc::serialize::serialize_archive_member(&module).unwrap(),
    ] {
        let decoded = verum_vbc::deserialize::deserialize_module(&encoded).unwrap();
        assert_eq!(
            decoded.functions[0].explicit_type_param_ids,
            module.functions[0].explicit_type_param_ids
        );
    }
}

#[test]
fn caller_method_shadow_uses_its_signature_id() {
    let module = compile(
        r#"
fn helper<Result>() -> Result { Result.default() }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> {
    fn build<Item>(self) -> Item { helper<Item>() }
}
"#,
    );
    assert_eq!(
        call(&module, "helper")[0],
        TypeRef::Generic(verum_vbc::types::TypeParamId(0x8000))
    );
}

#[test]
fn implicit_method_parameter_is_not_an_explicit_slot() {
    let module = compile_factory(
        r#"
type Answer is { value: Int };
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> {
    fn build<{Hidden}, Output: FromValue<Int>>(self, hidden: Hidden) -> Output { Output.from_value(7) }
}
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    factory.build<Answer>("unused").value
}
"#,
        ": FromValue<Int>",
        "Output.from_value(7)",
    );
    let args = call(&module, "Factory.build");
    assert_eq!(args[1], TypeRef::Concrete(verum_vbc::types::TypeId::TEXT));
    assert_eq!(args[2], TypeRef::Concrete(type_id(&module, "Answer")));
}

#[test]
fn value_generic_slots_keep_their_own_runtime_witness() {
    let ast = Parser::new("fn sample<const Count: Int, Output>() -> Output { Output.default() }")
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Function(func) = &ast.items[0].kind else {
        panic!()
    };
    let slots = VbcCodegen::declared_explicit_type_param_ids(func, &[], &[]);
    assert_eq!(
        slots,
        vec![
            Some(verum_vbc::types::TypeParamId(0)),
            Some(verum_vbc::types::TypeParamId(1))
        ]
    );
    let module = compile("fn sample<const Count: Int, Output>() -> Output { Output.default() }");
    assert_eq!(
        module
            .functions
            .iter()
            .find(|f| module.get_string(f.name).unwrap().ends_with("sample"))
            .unwrap()
            .explicit_type_param_ids,
        slots
    );
}

#[test]
fn context_parameter_does_not_renumber_registered_type_slot() {
    let source = "fn sample<using C, Output>() -> Output { Output.default() }";
    let ast = Parser::new(source).parse_module().unwrap();
    let verum_ast::ItemKind::Function(func) = &ast.items[0].kind else {
        panic!()
    };
    let slots = VbcCodegen::declared_explicit_type_param_ids(func, &[], &[]);
    assert_eq!(slots, vec![None, Some(verum_vbc::types::TypeParamId(0))]);
    let module = compile(source);
    assert_eq!(
        module
            .functions
            .iter()
            .find(|f| module.get_string(f.name).unwrap().ends_with("sample"))
            .unwrap()
            .explicit_type_param_ids,
        slots
    );
}

#[test]
fn bootstrap_declaration_authority_matches_body_descriptor() {
    let source = r#"
type Factory<Zed, First> is { zed: Zed, first: First };
implement<Zed, First> Factory<Zed, First> {
    fn build<First, Output>(self) -> Output { Output.default() }
}
"#;
    let ast = Parser::new(source).parse_module().unwrap();
    let verum_ast::ItemKind::Impl(implementation) = &ast.items[1].kind else {
        panic!()
    };
    let verum_ast::decl::ImplItemKind::Function(func) = &implementation.items[0].kind else {
        panic!()
    };
    let slots = VbcCodegen::declared_explicit_type_param_ids(
        func,
        &["Zed".into(), "First".into()],
        &["Zed".into(), "First".into()],
    );
    assert_eq!(
        slots,
        vec![
            Some(verum_vbc::types::TypeParamId(0x8000)),
            Some(verum_vbc::types::TypeParamId(2))
        ]
    );
    let module = compile(source);
    let method = module
        .functions
        .iter()
        .find(|f| {
            module
                .get_string(f.name)
                .unwrap()
                .ends_with("Factory.build")
        })
        .unwrap();
    assert_eq!(method.explicit_type_param_ids, slots);
}

#[test]
fn static_method_keeps_receiver_and_explicit_method_arguments() {
    let module = compile_factory(
        r#"
type Answer is { value: Int };
implement FromValue<Int> for Answer { fn from_value(value: Int) -> Self { Answer { value } } }
type Factory<Item> is { value: Item };
implement<Item> Factory<Item> { fn build<Output: FromValue<Int>>() -> Output { Output.from_value(7) } }
fn probe() -> Int { Factory<Int>.build<Answer>().value }
"#,
        ": FromValue<Int>",
        "Output.from_value(7)",
    );
    let args = call(&module, "Factory.build");
    assert_eq!(
        args,
        vec![
            TypeRef::Concrete(verum_vbc::types::TypeId::INT),
            TypeRef::Concrete(type_id(&module, "Answer"))
        ]
    );
}

#[test]
fn self_describing_legacy_descriptor_defaults_the_new_carrier() {
    let descriptor = verum_vbc::module::FunctionDescriptor::default();
    let mut value = serde_json::to_value(descriptor).unwrap();
    value
        .as_object_mut()
        .unwrap()
        .remove("explicit_type_param_ids");
    let decoded: verum_vbc::module::FunctionDescriptor = serde_json::from_value(value).unwrap();
    assert!(decoded.explicit_type_param_ids.is_empty());
}

#[test]
fn forward_method_nested_hole_uses_registered_generic_return() {
    let module = compile(
        r#"
type Factory<Item> is { value: Item };
fn probe() -> Int {
    let factory: Factory<Int> = Factory { value: 7 };
    let result: List<Maybe<Int>> = factory.build<List<_>>();
    7
}
implement<Item> Factory<Item> { fn build<Output>(self) -> Output { Output.default() } }
"#,
    );
    let args = call(&module, "Factory.build");
    assert!(
        matches!(&args[1], TypeRef::Instantiated { base, args } if *base == verum_vbc::types::TypeId::LIST && matches!(&args[0], TypeRef::Instantiated { .. })),
        "{args:?}"
    );
}

#[test]
fn mixed_static_receiver_keeps_its_value_witness() {
    let module = compile(
        r#"
type Sized<Item, const Count: Int> is { value: Item };
implement<Item, const Count: Int> Sized<Item, Count> {
    fn make(value: Item) -> Self { Self { value } }
}
fn probe() -> Int {
    let value: Sized<Int, 9> = Sized<Int, 9>.make(7);
    7
}
"#,
    );
    assert_eq!(
        call(&module, "Sized.make"),
        vec![
            TypeRef::Concrete(verum_vbc::types::TypeId::INT),
            TypeRef::ConstValue(9)
        ]
    );
}

#[test]
fn const_only_receiver_keeps_the_existing_value_witness() {
    let module = compile(
        r#"
type Fixed<const Count: Int> is { marker: Int };
implement<const Count: Int> Fixed<Count> { fn size(self) -> Int { Count } }
fn probe() -> Int {
    let value: Fixed<9> = Fixed { marker: 1 };
    value.size()
}
"#,
    );
    assert_eq!(call(&module, "Fixed.size"), vec![TypeRef::ConstValue(9)]);
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).unwrap().ends_with("probe"))
        .unwrap()
        .id;
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(value.as_i64(), 9);
}

#[test]
fn receiver_value_and_method_type_are_distinct_closure_witnesses() {
    let produced = compile(
        "type Cell<A, N: meta Int> is { value: A };
        implement<A, N: meta Int> Cell<A, N> {
            fn project<B>(&self, sample: B) -> Int { let read = || N; read() }
        }
        fn probe() -> Int { let c: Cell<Bool, 19> = Cell { value: true }; c.project<Int>(7) }",
    );
    let bytes = verum_vbc::serialize::serialize_module(&produced).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let args = call(&module, "Cell.project");
    assert_eq!(
        args,
        vec![
            TypeRef::Concrete(verum_vbc::types::TypeId::BOOL),
            TypeRef::ConstValue(19),
            TypeRef::Concrete(verum_vbc::types::TypeId::INT)
        ]
    );
    let entry = module
        .functions
        .iter()
        .find(|f| module.get_string(f.name).unwrap().ends_with("probe"))
        .unwrap()
        .id;
    let value = verum_vbc::interpreter::Interpreter::new(std::sync::Arc::new(module))
        .execute_function(entry)
        .unwrap();
    assert_eq!(value.as_i64(), 19);
}
