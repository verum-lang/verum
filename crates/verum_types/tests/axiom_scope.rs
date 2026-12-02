use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

fn errors(provider: &str, consumer: &str) -> List<Text> {
    let parser = FastParser::new();
    let ast = parser.parse_module_str(provider, FileId::new(1)).unwrap();
    let id = ModuleId::new(0);
    let path = ModulePath::from_str("trial.laws");
    let mut info = ModuleInfo::new(
        id,
        path.clone(),
        ast.clone(),
        FileId::new(1),
        provider.into(),
    );
    info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut registry = ModuleRegistry::new();
    registry.register(info);
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("trial.app");
    checker.set_current_cog("trial");
    checker.set_module_registry_direct(registry);
    checker.register_builtins();
    let module = parser.parse_module_str(consumer, FileId::new(2)).unwrap();
    checker.register_stdlib_types_for_module(&module);
    let mut faults = checker.prepare_module_declarations(&module);
    if faults.is_empty() {
        checker.with_module_declarations(&module, |checker| {
            for item in &module.items {
                if !matches!(item.kind, ItemKind::Mount(_)) {
                    if let Err(fault) = checker.check_item(item) {
                        faults.push(fault);
                        break;
                    }
                }
            }
        });
    }
    faults.extend(checker.take_deferred_errors());
    faults
        .iter()
        .chain(checker.diagnostic_sources().iter())
        .map(|fault| fault.to_string().into())
        .collect()
}

#[test]
fn local_and_mounted_calls_use_the_same_quantified_parameters() {
    let declaration = "public axiom same<T>(x: T, y: T) -> Bool;";
    for candidate in [declaration, "mount trial.laws.same;"] {
        for (body, should_pass) in [
            ("same(11, 12)", true),
            ("same(true, false)", true),
            ("same(11, true)", false),
            ("same(11)", false),
        ] {
            let consumer = format!("{candidate} fn probe() -> Bool {{ {body} }}");
            let result = errors(declaration, &consumer);
            assert_eq!(result.is_empty(), should_pass, "{consumer}: {result:?}");
        }
    }
    let forward = format!("fn probe() -> Bool {{ same(11, 12) }} {declaration}");
    assert!(errors("", &forward).is_empty());
}

#[test]
fn proof_only_and_target_disabled_declarations_have_no_term_binding() {
    for declaration in [
        "public axiom hidden(n: Int) ensures n == n;",
        "@cfg(target_os = \"unreal_platform\") public axiom hidden(n: Int) -> Bool;",
    ] {
        for head in [declaration, "mount trial.laws.hidden;"] {
            let result = errors(
                declaration,
                &format!("{head} fn probe() -> Bool {{ hidden(2) }}"),
            );
            assert!(result.iter().any(|e| e.contains("hidden")), "{result:?}");
        }
    }
}

#[test]
fn unknown_declared_parameter_type_is_rejected() {
    let declaration = "public axiom made_up(x: AbsentCarrier) -> Bool;";
    for head in [declaration, "mount trial.laws.made_up;"] {
        let result = errors(
            declaration,
            &format!("{head} fn probe() -> Bool {{ made_up(2) }}"),
        );
        assert!(
            result.iter().any(|e| e.contains("AbsentCarrier")),
            "{result:?}"
        );
    }
}

#[test]
fn a_bound_axiom_preserves_call_requirements_and_lexical_shadowing() {
    let declaration = r#"
        type Accepted is protocol { fn valid(&self) -> Bool; };
        implement Accepted for Int { fn valid(&self) -> Bool { true } }
        public axiom observe<T: Accepted>(value: T) -> Bool;
    "#;
    assert!(
        errors(
            "",
            &format!("{declaration} fn sample() -> Bool {{ observe(11) }}")
        )
        .is_empty()
    );
    let refused = errors(
        "",
        &format!("{declaration} fn sample() -> Bool {{ observe(false) }}"),
    );
    assert!(
        refused.iter().any(|e| e.contains("Accepted")),
        "{refused:?}"
    );
    let shadowed =
        format!("{declaration} fn sample() -> Int {{ let observe = |x: Int| x + 1; observe(11) }}");
    assert!(errors("", &shadowed).is_empty());
}

#[test]
fn an_inline_axiom_binds_only_its_declaring_module_or_an_explicit_import() {
    let namespace = r#"
        module laws {
            public axiom observe(n: Int) -> Bool;
            axiom secret(n: Int) -> Bool;
            fn inside() -> Bool { observe(2) }
        }
    "#;
    assert!(errors("", namespace).is_empty());
    for (expression, allowed) in [
        ("laws.observe(2)", true),
        ("observe(2)", false),
        ("laws.secret(2)", false),
    ] {
        let source = format!("{namespace} fn probe() -> Bool {{ {expression} }}");
        let result = errors("", &source);
        assert_eq!(result.is_empty(), allowed, "{source}: {result:?}");
    }
}
