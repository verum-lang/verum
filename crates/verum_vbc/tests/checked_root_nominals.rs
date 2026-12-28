#![cfg(feature = "codegen")]

//! Checked factory results and explicit type paths must select the same owner.
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    codegen::{CodegenConfig, CodegenErrorKind, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
};

fn wire(module: &VbcModule) -> VbcModule {
    let decoded = deserialize_module(&serialize_module(module).unwrap()).unwrap();
    verum_vbc::validate::validate_module(&decoded).unwrap();
    decoded
}

fn parameter(module: &VbcModule, name: &str) -> TypeId {
    let function = module
        .get_function(module.find_function_by_name(name).unwrap())
        .unwrap();
    let [Some(TypeRef::Concrete(id))] = function.semantic_parameter_types().unwrap() else {
        panic!("no concrete parameter for {name}");
    };
    *id
}

fn origin(module: &VbcModule, id: TypeId) -> &str {
    module
        .get_string(module.get_type(id).unwrap().origin_module.unwrap())
        .unwrap()
}

#[test]
fn checked_local_application_retains_both_root_declarations() {
    let source = r#"
        type Payload is { value: Int };
        type Packet<T> is { item: T };
        fn duplicate(source: &Packet<Payload>) -> Packet<Payload> { source.clone() }
        fn main() -> Int {
            let original = Packet { item: Payload { value: 5 } };
            let mut copied = duplicate(&original);
            copied.item.value = 68;
            original.item.value + copied.item.value
        }
    "#;
    let mut ast = Parser::new(source).parse_module().unwrap();
    let mut checker = verum_types::TypeChecker::with_minimal_context();
    checker.register_builtins();
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(
        ast.items
            .iter()
            .filter_map(|item| checker.check_item(item).err()),
    );
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checker.diagnostic_sources().is_empty());
    checker.commit_resolved_call_targets(&mut ast);
    let source = VbcCodegen::new().compile_module(&ast).unwrap();
    for module in [wire(&source), source] {
        let duplicate = module
            .get_function(module.find_function_by_name("duplicate").unwrap())
            .unwrap();
        let Some(TypeRef::Instantiated { base, args }) = &duplicate.semantic_return else {
            panic!("expected the declared packet application");
        };
        let [TypeRef::Concrete(payload)] = args.as_slice() else {
            panic!("expected the declared argument");
        };
        assert_ne!(base, payload);
        assert_eq!(origin(&module, *base), "");
        assert_eq!(origin(&module, *payload), "");
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn anonymous_root_and_inline_namesake_remain_distinct_in_both_orders() {
    let root = "type Token is { value: Int };";
    let child = "module nested { public type Token is { other: Int }; }";
    for (first, second) in [(root, child), (child, root)] {
        let source = format!(
            r#"
            {first}
            {second}
            fn outer(x: cog.Token) -> Int {{ 1 }}
            fn inner(x: cog.nested.Token) -> Int {{ 2 }}
        "#
        );
        let module = VbcCodegen::new()
            .compile_module(&Parser::new(&source).parse_module().unwrap())
            .unwrap();
        for module in [wire(&module), module] {
            let outer = parameter(&module, "outer");
            let inner = parameter(&module, "inner");
            assert_ne!(outer, inner);
            assert_eq!(origin(&module, outer), "");
            assert_eq!(origin(&module, inner), "nested");
        }
    }
}

fn reject(mut compiler: VbcCodegen, written: &str) {
    let source = format!(
        "type Token is {{ value: Int }}; module nested {{ public type Token is {{ other: Int }}; }}
        fn probe(x: {written}) -> Int {{ 0 }}"
    );
    let ast = Parser::new(&source).parse_module().unwrap();
    let error = compiler.collect_unit_declarations(&[&ast]).unwrap_err();
    assert!(
        matches!(&error.kind, CodegenErrorKind::InvalidSourceSignature(message)
        if message.contains(&format!("unresolved nominal type '{written}'"))),
        "{error}"
    );
}

#[test]
fn foreign_prefixes_and_unknown_owners_cannot_borrow_the_local_slot() {
    // An absent namespace must be an identifier. The keyword `unknown`
    // in leading position would test the parser's top type instead.
    for written in [
        "missing_vendor.Token",
        "cog.missing_vendor.Token",
        "missing_vendor.cog.Token",
    ] {
        reject(VbcCodegen::new(), written);
    }
    reject(
        VbcCodegen::with_config(CodegenConfig::new("foreign")),
        "cog.Token",
    );
}

#[test]
fn imported_cog_namespace_owns_hits_misses_and_private_declarations() {
    let producer = |owner: &str, decl: &str| {
        let source = format!("module {owner}; {decl}");
        let ast = Parser::new(&source).parse_module().unwrap();
        let module = VbcCodegen::with_config(CodegenConfig::new(owner))
            .compile_module(&ast)
            .unwrap();
        let mut generator = VbcCodegen::new();
        generator.import_archive_module_types(&wire(&module));
        generator
    };
    let mut generator = producer("cog", "public type Token is { other: Int };");
    let ast = Parser::new("type Token is { value: Int }; fn probe(x: cog.Token) -> Int { 0 }")
        .parse_module()
        .unwrap();
    let module = generator.compile_additional_module(&ast).unwrap();
    for module in [wire(&module), module] {
        assert_eq!(origin(&module, parameter(&module, "probe")), "cog");
    }
    for owner in ["cog", "cog.nested"] {
        let written = format!("{owner}.Token");
        reject(
            producer(owner, "public type Other is { value: Int };"),
            &written,
        );
        reject(producer(owner, "type Token is { value: Int };"), &written);
    }
}
