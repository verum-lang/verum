//! Default argument expressions elaborate in their defining lexical scope,
//! never capturing caller locals, caller modules, caller helpers, or ambient
//! foreign constants (T2318).
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, CodegenError, ItemFailurePolicy, VbcCodegen},
    interpreter::Interpreter,
    module::VbcModule,
};

fn codegen(owner: &str) -> VbcCodegen {
    VbcCodegen::with_config(
        CodegenConfig::new(owner)
            .with_validation()
            .with_strict_codegen(),
    )
}

fn wire(module: &VbcModule) -> VbcModule {
    verum_vbc::validate::validate_module(module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module(
        &verum_vbc::serialize::serialize_module(module).unwrap(),
    )
    .unwrap();
    verum_vbc::validate::validate_module(&decoded).unwrap();
    decoded
}

fn run_source_and_wire(module: VbcModule, entry: &str, expected: i64) {
    for image in [module.clone(), wire(&module)] {
        let id = image.find_function_by_name(entry).unwrap();
        let mut vm = Interpreter::new(Arc::new(image));
        vm.run_global_ctors().unwrap();
        let value = vm.execute_function(id).unwrap();
        assert_eq!(value.try_as_i64(), Some(expected), "{entry}: {value:?}");
    }
}

fn compile_units(units: &[(&str, &str)]) -> Result<VbcModule, CodegenError> {
    let parsed: Vec<(&str, _)> = units
        .iter()
        .map(|(owner, src)| (*owner, Parser::new(src).parse_module().unwrap()))
        .collect();
    let refs: Vec<(&str, &_)> = parsed.iter().map(|(o, m)| (*o, m)).collect();
    let mut generator = codegen("fixture");
    generator.initialize();
    generator.collect_owned_unit_declarations(&refs)?;
    generator.resolve_pending_imports();
    generator.compile_owned_unit_items(&refs, ItemFailurePolicy::Strict)?;
    generator.finalize_module()
}

#[test]
fn nonliteral_default_uses_declaring_scope_without_capturing_caller_local() {
    let source = r#"
        const seed: Int = 42;
        fn selected(value: Int = seed) -> Int { value }
        fn probe() -> Int {
            let seed = 7;
            selected()
        }
    "#;
    let parsed = Parser::new(source).parse_module().unwrap();
    let module = codegen("fixture").compile_module(&parsed).unwrap();
    run_source_and_wire(module, "fixture.probe", 42);
}

#[test]
fn cross_module_default_uses_provider_constants_helpers_and_types() {
    let provider = r#"
        module fixture.provider;
        const seed: Int = 42;
        const SEED: Int = 100;
        fn helper() -> Int { seed + SEED }
        public type Payload is { a: Int, b: Int, c: Int };
        public fn selected(value: Int = helper()) -> Int { value }
        public fn generic_selected<T>(value: T = Payload { a: 1, b: 2, c: 3 }) -> Int { T.size }
    "#;
    let consumer = r#"
        module fixture.consumer;
        mount fixture.provider.{selected, generic_selected, Payload as ProviderPayload};
        const seed: Int = 7;
        const SEED: Int = 9;
        fn helper() -> Int { 999 }
        type Payload is { only: Int };
        public fn probe() -> Int {
            let seed = 1;
            let helper = || 888;
            let v = selected();
            let sz = generic_selected();
            if sz != ProviderPayload.size { return -1; }
            v
        }
    "#;
    for reverse in [false, true] {
        let mut units = vec![("fixture", provider), ("fixture", consumer)];
        if reverse {
            units.reverse();
        }
        let module = compile_units(&units).unwrap();
        run_source_and_wire(module, "fixture.consumer.probe", 142);
    }
}

#[test]
fn nested_default_calls_preserve_outer_and_inner_defining_scopes() {
    let provider = r#"
        module fixture.provider;
        const base: Int = 30;
        fn inner(x: Int = base) -> Int { x + 12 }
        public fn outer(y: Int = inner()) -> Int { y }
    "#;
    let consumer = r#"
        module fixture.consumer;
        mount fixture.provider.outer;
        const base: Int = 5;
        fn inner() -> Int { 999 }
        public fn probe() -> Int {
            let base = 1;
            let x = outer();
            x + base
        }
    "#;
    let module = compile_units(&[("fixture", provider), ("fixture", consumer)]).unwrap();
    run_source_and_wire(module, "fixture.consumer.probe", 43);
}

#[test]
fn unbound_caller_local_cannot_be_captured_by_default_expression() {
    let source = r#"
        fn selected(value: Int = caller_only) -> Int { value }
        fn probe() -> Int {
            let caller_only = 7;
            selected()
        }
    "#;
    let parsed = Parser::new(source).parse_module().unwrap();
    assert!(
        codegen("fixture").compile_module(&parsed).is_err(),
        "default expression captured caller local `caller_only`"
    );
}

#[test]
fn consumer_uppercase_const_cannot_leak_into_provider_default() {
    let provider = r#"
        module fixture.provider;
        public fn selected(value: Int = CONSUMER_ONLY) -> Int { value }
    "#;
    let consumer = r#"
        module fixture.consumer;
        mount fixture.provider.selected;
        const CONSUMER_ONLY: Int = 77;
        public fn probe() -> Int { selected() }
    "#;
    assert!(
        compile_units(&[("fixture", provider), ("fixture", consumer)]).is_err(),
        "ambient uppercase const leaked across modules into provider default"
    );
}

#[test]
fn archive_imported_nonliteral_default_refuses_explicitly_without_caller_capture() {
    let provider_src = r#"
        module fixture.provider;
        const seed: Int = 42;
        public fn selected(value: Int = seed) -> Int { value }
    "#;
    let provider_ast = Parser::new(provider_src).parse_module().unwrap();
    let mut producer = codegen("fixture.provider");
    let library = wire(&producer.compile_module(&provider_ast).unwrap());

    let consumer_src = r#"
        module fixture.consumer;
        mount fixture.provider.selected;
        public fn probe() -> Int {
            let seed = 7;
            selected()
        }
    "#;
    let consumer_ast = Parser::new(consumer_src).parse_module().unwrap();
    let mut consumer = codegen("fixture.consumer");
    consumer.initialize();
    consumer.import_functions(&producer.export_functions());
    consumer
        .import_bootstrap_nominal_dependencies(&[&consumer_ast], &[&library])
        .unwrap();
    let map = library
        .functions
        .iter()
        .map(|f| {
            let name = library.strings.get(f.name).unwrap();
            (f.id.0, consumer.ctx_mut().lookup_function(name).unwrap().id)
        })
        .collect();
    assert!(consumer.merge_archive_function_bodies(&library, &map) > 0);
    consumer
        .collect_owned_unit_declarations(&[("fixture.consumer", &consumer_ast)])
        .unwrap();
    consumer.resolve_pending_imports();
    let error = consumer
        .compile_owned_unit_items(&[("fixture.consumer", &consumer_ast)], ItemFailurePolicy::Strict)
        .expect_err("archive-imported non-literal default must refuse explicitly");
    let message = error.to_string();
    assert!(
        message.contains("defining lexical scope"),
        "expected explicit defining-lexical-scope refusal, got: {message}"
    );
}

#[test]
fn cyclic_default_argument_fails_cleanly_at_bounded_depth() {
    for source in [
        r#"
            fn loop_def(x: Int = loop_def()) -> Int { x }
            fn probe() -> Int { loop_def() }
        "#,
        r#"
            fn a(x: Int = b()) -> Int { x }
            fn b(y: Int = a()) -> Int { y }
            fn probe() -> Int { a() }
        "#,
    ] {
        let parsed = Parser::new(source).parse_module().unwrap();
        let error = codegen("fixture")
            .compile_module(&parsed)
            .expect_err("cyclic default must fail cleanly");
        assert!(
            error.to_string().contains("cyclic default argument"),
            "unexpected error for cyclic default: {error}"
        );
    }
}
