//! Callable values and constructors are selected by declarations, never case.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
};

fn execute(source: &str, expected: i64) {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let module = VbcCodegen::with_config(CodegenConfig::new("callables"))
        .compile_module(&ast).expect("declared callable");
    execute_module(module, expected, |_| {});
}

fn execute_module(module: verum_vbc::VbcModule, expected: i64, check: impl Fn(&verum_vbc::VbcModule)) {
    let restored = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
    for module in [module, restored] {
        check(&module);
        let entry = module.find_function_by_name("callables.probe").unwrap();
        let mut interpreter = Interpreter::new(Arc::new(module));
        interpreter.run_global_ctors().unwrap();
        assert_eq!(interpreter.execute_function(entry).unwrap().try_as_i64(), Some(expected));
    }
}

#[test]
fn constants_and_static_cells_invoke_the_stored_callable() {
    for name in ["HANDLER", "Handler", "handler"] {
        for storage in ["const", "static", "static mut", "@thread_local static"] {
            execute(&format!(
                "fn apply(value: Int) -> Int {{ value * 2 + 1 }}
                 {storage} {name}: fn(Int) -> Int = apply;
                 fn probe() -> Int {{ {name}(36) }}"
            ), 73);
        }
        execute(&format!(
            "fn apply(value: Int) -> Int {{ value * 2 + 1 }}
             fn probe() -> Int {{ static {name}: fn(Int) -> Int = apply; {name}(36) }}"
        ), 73);
    }
}

const LOCAL: &str = "fn first(value: Int) -> Int { 11 }
        static HANDLER: fn(Int) -> Int = first;
        fn probe() -> Int { let HANDLER = |value| value + 1; HANDLER(72) }";

fn checked(source: &str) -> (verum_ast::Module, verum_types::TypeChecker) {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = verum_types::TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("callables");
    checker.set_current_cog("callables");
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(ast.items.iter().filter_map(|item| checker.check_item(item).err()));
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{errors:?}");
    assert!(checker.diagnostic_sources().is_empty(), "{:?}", checker.diagnostic_sources());
    (ast, checker)
}

#[test]
fn a_local_callable_shadows_a_global_callable() {
    use verum_vbc::types::{TypeId, TypeRef};
    for (source, expected) in [
        (LOCAL.to_owned(), TypeId::INT),
        (LOCAL.replace("value + 1", "value").replace("(72)", "(73)"), TypeId::INT),
        (LOCAL.replace("value + 1", "if value { 73 } else { 12 }").replace("(72)", "(true)"), TypeId::BOOL),
    ] {
        let (mut transferred, mut checker) = checked(&source);
        let mut direct = transferred.clone();
        checker.commit_resolved_call_targets(&mut direct);
        checker.take_type_registry().apply_checked_source_facts(
            &mut transferred,
            &checker.take_resolved_call_targets(),
            &checker.take_deref_adjustments(),
        );
        for ast in [direct, transferred] {
            let module = VbcCodegen::with_config(CodegenConfig::new("callables"))
                .compile_module(&ast).expect("checked declaration");
            execute_module(module, 73, |image| {
                let closure = image.functions.iter().find(|f| f.closure_capture_count.is_some()).unwrap();
                assert_eq!(closure.semantic_parameter_types().unwrap(), [None,Some(TypeRef::Concrete(expected))]);
            });
        }
    }
}

#[test]
fn an_unchecked_local_cannot_borrow_the_shadowed_globals_signature() {
    let ast = Parser::new(LOCAL).parse_module().unwrap();
    let err = VbcCodegen::with_config(CodegenConfig::new("callables"))
        .compile_module(&ast).expect_err("no checked inputs");
    assert!(matches!(&err.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
        if message == "owned closure parameter requires a complete declaration and binding inventory"), "{err}");
    let span = err.span.unwrap();
    assert_eq!(&LOCAL[span.start as usize..span.end as usize], "|value| value + 1");
}

#[test]
fn inferring_a_nominal_input_does_not_prove_its_moves_were_checked() {
    let source = r#"
        type affine Token is { value: Int };
        fn take(x: Token) -> Int { x.value }
        fn probe() -> Int {
            let f = |value| { take(value); take(value) };
            f(Token { value: 73 })
        }
    "#;
    for (source, declared) in [
        (source.to_owned(), false),
        (source.replace("let f =", "let f: fn(Token) -> Int ="), true),
    ] {
        let mut ast = Parser::new(&source).parse_module().unwrap();
        let mut checker = verum_types::TypeChecker::with_minimal_context();
        checker.register_builtins();
        checker.set_current_module_path("callables");
        checker.set_current_cog("callables");
        let mut errors = checker.prepare_module_declarations(&ast);
        errors.extend(ast.items.iter().filter_map(|item| checker.check_item(item).err()));
        errors.extend(checker.take_deferred_errors());
        if errors.iter().chain(checker.diagnostic_sources()).any(|err|
            matches!(err, verum_types::TypeError::MovedValueUsed { name, .. } if name.as_str() == "value"))
        {
            continue;
        }
        assert!(!declared, "the typed parameter must receive a move diagnostic");
        assert!(errors.is_empty() && checker.diagnostic_sources().is_empty());
        checker.commit_resolved_call_targets(&mut ast);
        let err = VbcCodegen::with_config(CodegenConfig::new("callables"))
            .compile_module(&ast).expect_err("a late nominal type cannot certify an earlier move");
        assert!(matches!(&err.kind, verum_vbc::codegen::CodegenErrorKind::UnsupportedExpr(message)
            if message == "owned closure parameter requires a complete declaration and binding inventory"), "{err}");
        let span = err.span.unwrap();
        assert_eq!(&source[span.start as usize..span.end as usize], "|value| { take(value); take(value) }");
    }
}

#[test]
fn undeclared_callees_cannot_fabricate_a_variant() {
    for callee in ["MISSING", "Missing", "missing", "Absent.Variant"] {
        let source = format!("fn probe() {{ {callee}(7); }}");
        let ast = Parser::new(&source).parse_module().unwrap();
        let result = VbcCodegen::with_config(CodegenConfig::new("callables"))
            .compile_module(&ast);
        assert!(result.is_err(), "undeclared callee {callee} produced bytecode");
    }
}

#[test]
fn declared_tuple_and_sum_constructors_keep_their_payloads() {
    execute("type Number is (Int); type Outcome is Value(Int) | Empty;
        fn probe() -> Int { match Outcome.Value(Number(73).0) {
            Outcome.Value(value) => value, Outcome.Empty => 0,
        } }", 73);
}

#[test]
fn declared_generic_receivers_keep_deferred_method_dispatch() {
    let ast = Parser::new("type Factory is protocol { fn make(value: Self) -> Self; };
        fn select<T: Factory>(value: T) -> T { T.make(value) }")
        .parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new("callables"))
        .compile_module(&ast).expect("declared generic receiver");
}
