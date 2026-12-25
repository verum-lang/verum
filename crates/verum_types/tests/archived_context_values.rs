//! Archived context contracts are visible before their first value binding.
use verum_ast::ItemKind;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::{Type, TypeChecker};

fn checker() -> TypeChecker {
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_module_path("library");
    let module = Parser::new(
        "public context Instrument { fn read(x:Int)->Int; fn roundtrip<T>(x:T)->T; }
         public context Unused { fn value()->Bool; }",
    )
    .parse_module()
    .unwrap();
    for item in &module.items {
        let ItemKind::Context(decl) = &item.kind else {
            panic!("expected context");
        };
        checker.register_archived_context(decl.name.name.clone(), decl.clone());
    }
    checker.set_current_module_path("client");
    checker
}

fn check(checker: &mut TypeChecker, source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().unwrap();
    let mut errors = checker.prepare_module_declarations(&module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    let mut messages: List<Text> = errors.iter().map(|e| format!("{e:?}").into()).collect();
    messages.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| Text::from(format!("{d:?}"))),
    );
    messages
}

fn materialized(checker: &TypeChecker, name: &str) -> bool {
    let name = Text::from(name);
    assert!(checker.context_resolver().is_context_defined(&name));
    matches!(
        checker.context_resolver().get_context_type(&name),
        Some(Type::Record(_))
    )
}

#[test]
fn only_the_used_record_is_built_and_generic_names_do_not_escape() {
    let mut checker = checker();
    checker.context_mut().define_type("T", Type::bool());
    let errors = check(&mut checker, "fn plain()->Int { 1 }");
    assert!(errors.is_empty(), "{errors:?}");
    assert!(!materialized(&checker, "Instrument"));
    let errors = check(
        &mut checker,
        "fn first()->Int using [Instrument] { Instrument.read(3) }
         fn second()->Bool using [Instrument] { Instrument.roundtrip(true) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
    assert!(materialized(&checker, "Instrument"));
    assert!(!materialized(&checker, "Unused"));
    assert_eq!(checker.context_mut().lookup_type("T"), Some(&Type::bool()));
}

#[test]
fn archived_contracts_still_reject_undeclared_unknown_and_mistyped_calls() {
    for (source, diagnostic) in [
        ("fn bad()->Int { Instrument.read(0) }", "MissingContext"),
        (
            "fn bad()->Int using [Instrument] { Instrument.missing(0) }",
            "UndefinedContextMethod",
        ),
        (
            "fn bad()->Int using [Instrument] { Instrument.read(true) }",
            "Mismatch",
        ),
    ] {
        let errors = check(&mut checker(), source);
        assert!(
            errors.iter().any(|e| e.contains(diagnostic)),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn a_context_value_cannot_cache_an_unrelated_consumer_binder() {
    let mut checker = checker();
    let module = Parser::new("context Timepiece { fn elapsed()->Duration; }")
        .parse_module()
        .unwrap();
    let ItemKind::Context(decl) = &module.items[0].kind else {
        unreachable!()
    };
    checker.register_archived_context("Timepiece".into(), decl.clone());
    let caller = Type::Var(verum_types::ty::TypeVar::fresh());
    checker
        .context_mut()
        .define_type("Duration", caller.clone());
    let errors = check(
        &mut checker,
        "fn first() using [Timepiece] {} fn second() using [Timepiece] {}",
    );
    assert!(errors.is_empty(), "{errors:?}");
    let Some(Type::Record(fields)) = checker
        .context_resolver()
        .get_context_type(&"Timepiece".into())
    else {
        panic!("missing projected record");
    };
    let Type::Function { return_type, .. } = fields.get(&Text::from("elapsed")).unwrap() else {
        panic!("missing context method signature");
    };
    assert_ne!(return_type.as_ref(), &caller);
    assert_eq!(checker.context_mut().lookup_type("Duration"), Some(&caller));
}

#[test]
fn a_local_context_replaces_the_pending_archive_projection() {
    let mut checker = checker();
    let errors = check(
        &mut checker,
        "context Instrument { fn local()->Bool; }
         fn use_local()->Bool using [Instrument] { Instrument.local() }",
    );
    assert!(errors.is_empty(), "{errors:?}");
    let Some(Type::Record(fields)) = checker
        .context_resolver()
        .get_context_type(&"Instrument".into())
    else {
        panic!("expected a local record");
    };
    assert!(fields.contains_key(&Text::from("local")));
    assert!(!fields.contains_key(&Text::from("read")));
}
