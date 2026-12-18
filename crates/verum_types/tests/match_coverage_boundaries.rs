//! Conditional arms must not disable source match coverage checking.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(declarations: &str, parameter: &str, expression: &str, checking: bool) -> List<Text> {
    let function = if checking {
        format!("fn probe({parameter}) -> Int {{{expression}}}")
    } else {
        format!("fn probe({parameter}) {{let result = {expression};}}")
    };
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    check_source(&mut checker, &format!("{declarations} {function}"))
}

fn check_source(checker: &mut TypeChecker, source: &str) -> List<Text> {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let declarations = checker.prepare_module_declarations(&ast);
    assert!(declarations.is_empty(), "{declarations:?}");
    let mut errors: List<Text> = List::new();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(Text::from(format!("{error:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.is_error())
            .map(|diagnostic| Text::from(format!("{:?} {}", diagnostic.code(), diagnostic.message()))),
    );
    let displayed = checker.diagnostics().iter().filter(|d| d.code() == Some("E0601")).count();
    let recovered = checker.diagnostic_sources().iter()
        .filter(|error| error.to_diagnostic().code() == Some("E0601"))
        .count();
    assert_eq!(recovered, displayed, "source admission must receive every match coverage error");
    errors
}

#[test]
fn guards_do_not_disable_boolean_or_variant_coverage() {
    for checking in [false, true] {
        for (declarations, parameter, expression) in [
            (
                "",
                "value: Bool",
                "match value {true if false => 1, false => 0}",
            ),
            (
                "type State is | Idle | Busy;",
                "value: State",
                "match value {State.Idle if false => 1, State.Busy => 0}",
            ),
        ] {
            let errors = errors(declarations, parameter, expression, checking);
            assert!(
                errors.iter().any(|error| error.contains("E0601")),
                "checking={checking}: {errors:?}"
            );
        }
    }
}

#[test]
fn integer_patterns_require_coverage_of_remaining_values() {
    for checking in [false, true] {
        for expression in [
            "match value {0 => 5, 1 => 99}",
            "match value {0 => 5, _ if false => 99}",
        ] {
            let errors = errors("", "value: Int", expression, checking);
            assert!(
                errors.iter().any(|error| error.contains("E0601")),
                "checking={checking}: {errors:?}"
            );
        }
    }
}

#[test]
fn unproved_guards_are_not_reported_as_concrete_counterexamples() {
    for checking in [false, true] {
        let errors = errors(
            "",
            "value: Int",
            "match value {n if n < 0 => 1, n if n >= 0 => 2}",
            checking,
        );
        assert!(
            errors
                .iter()
                .any(|error| error.contains("coverage") && error.contains("not established")),
            "{errors:?}"
        );
        assert!(
            errors.iter().all(|error| !error.contains("not covered")),
            "{errors:?}"
        );
    }
}

#[test]
fn unconditional_coverage_remains_valid_with_conditional_arms() {
    for checking in [false, true] {
        for (declarations, parameter, expression) in [
            (
                "",
                "value: Bool",
                "match value {true if value => 1, true => 2, false => 0}",
            ),
            ("", "value: Int", "match value {0 if false => 1, _ => 2}"),
            ("", "value: Int", "match value {0 => 1, _ => 2}"),
            (
                "type State is | Idle | Busy;",
                "value: State",
                "match value {State.Idle if false => 1, State.Idle => 2, State.Busy => 0}",
            ),
        ] {
            let errors = errors(declarations, parameter, expression, checking);
            assert!(
                errors.is_empty(),
                "checking={checking}: {expression}: {errors:?}"
            );
        }
    }
}

#[test]
fn refined_matches_keep_their_declared_domain_in_both_directions() {
    for checking in [false, true] {
        let parameter = "value: Int{it >= 0 && it <= 100}";
        let missing = errors(
            "",
            parameter,
            "match value {_ if false => 99, 0 => 0, 50 => 1, 100 => 2}",
            checking,
        );
        assert!(
            missing.iter().any(|error| error.contains("E0601")),
            "{missing:?}"
        );
        let complete = errors("", parameter, "match value {0..=100 => 1}", checking);
        assert!(complete.is_empty(), "{complete:?}");
        let unknown = errors(
            "",
            "value: Int{it % 2 == 0}",
            "match value {0 => 1}",
            checking,
        );
        assert!(
            unknown
                .iter()
                .any(|error| error.contains("coverage is not established")),
            "{unknown:?}"
        );
        assert!(
            unknown.iter().all(|error| !error.contains("not covered")),
            "{unknown:?}"
        );
    }
}

#[test]
fn nested_variant_coverage_follows_each_tuple_field() {
    let definitions = "type Side<T> is Hit(T) | Miss; type Step<T> is Yield(T) | End;";
    for checking in [true, false] {
        let ty = "value:Step<(Side<Int>,Side<Bool>)>";
        let all = "match value { Step.End => 1, Step.Yield((Side.Miss, _)) => 2,
            Step.Yield((Side.Hit(_), Side.Miss)) => 3,
            Step.Yield((Side.Hit(_), Side.Hit(_))) => 4 }";
        let found = errors(definitions, ty, all, checking);
        assert!(found.is_empty(), "{found:?}");
        let guarded = "match value { Step.End => 1, Step.Yield((Side.Miss, _)) => 2,
            Step.Yield((Side.Hit(_), Side.Miss)) => 3,
            Step.Yield((Side.Hit(_), Side.Hit(_))) if false => 4 }";
        let found = errors(definitions, ty, guarded, checking);
        assert!(
            found
                .iter()
                .any(|e| e.contains("coverage is not established")),
            "{found:?}"
        );
        let missing = "match value { Step.End => 1, Step.Yield((Side.Miss, _)) => 2,
            Step.Yield((Side.Hit(_), Side.Miss)) => 3 }";
        let found = errors(definitions, ty, missing, checking);
        assert!(
            found
                .iter()
                .any(|e| e.contains("E0601") && e.contains("Yield")),
            "{found:?}"
        );
    }
}

#[test]
fn nominal_products_use_declared_slots_and_rest_width() {
    let decl = "type Sample<A, B> is (Int, B, Int, A); type Entry<T> is Saved(Sample<T, Char>) | Absent;";
    for checking in [true, false] {
        let parameter = "value: Entry<Bool>";
        let complete = "match value { Saved((_, .., true)) => 1, Saved((_, .., false)) => 2, Absent => 3 }";
        let found = errors(decl, parameter, complete, checking);
        assert!(found.is_empty(), "{found:?}");
        let zero = "match value { Saved((_, _, _, .., true)) => 1, Saved((_, _, _, .., false)) => 2, Absent => 3 }";
        let found = errors(decl, parameter, zero, checking);
        assert!(found.is_empty(), "{found:?}");
        for (expression, missing) in [
            ("match value { Saved((_, .., true)) => 1, Absent => 2 }", "Saved"),
            ("match value { Saved((_, .., _)) => 1 }", "Absent"),
            ("match value { Saved((_, .., true)) => 1, Saved((_, .., false)) if false => 2, Absent => 3 }", "not established"),
        ] {
            let found = errors(decl, parameter, expression, checking);
            assert!(found.iter().any(|e| e.contains("E0601") && e.contains(missing)), "{found:?}");
        }
    }
}

#[test]
fn borrowed_positional_fields_keep_cross_product_constraints() {
    let decl = "type Pair is Both(Bool, Bool);";
    for checking in [true, false] {
        let parameter = "value: &mut Pair";
        let complete = "match value { &Pair.Both(true, _) => 1, &Pair.Both(false, _) => 0 }";
        let found = errors(decl, parameter, complete, checking);
        assert!(found.is_empty(), "{found:?}");
        for expression in [
            "match value { &Pair.Both(true, true) => 1, &Pair.Both(false, false) => 0 }",
            "match value { &Pair.Both(_, true) => 1 }",
        ] {
            let found = errors(decl, parameter, expression, checking);
            assert!(found.iter().any(|e| e.contains("E0601") && e.contains("Both")), "{found:?}");
        }
        let invalid = "match value { &mut Pair.Both(_, _) => 1 }";
        let found = errors(decl, "value: &Pair", invalid, checking);
        assert!(found.iter().any(|e| e.contains("shared reference")), "{found:?}");
    }
}

#[test]
fn an_unrelated_tuple_with_the_same_name_cannot_supply_the_layout() {
    for (owner, arity) in [("alpha", 2), ("beta", 4)] {
        let mut checker = TypeChecker::new();
        checker.register_primitives();
        for (module, source) in [
            ("alpha", "public type Block<T> is (Int, T);"),
            ("beta", "public type Block<T> is (Int, Int, Int, T);"),
        ] {
            checker.set_current_module_path(module);
            let found = check_source(&mut checker, source);
            assert!(found.is_empty(), "{module}: {found:?}");
        }
        checker.set_current_module_path("consumer");
        let prefix = "_, ".repeat(arity - 1);
        let source = format!("type Packet is Ready({owner}.Block<Bool>) | Empty;
            fn inspect(value: Packet) -> Int {{
                match value {{ Ready(({prefix}true)) => 1, Ready(({prefix}false)) => 2, Empty => 0 }}
            }}");
        let found = check_source(&mut checker, &source);
        assert!(found.is_empty(), "{source}: {found:?}");
    }
}

#[test]
fn explicit_reference_patterns_cannot_change_the_owner_or_strengthen_a_loan() {
    let decl = "type Pair is Both(Int, Int); type Other is Both(Int, Int); type Alias = Pair;";
    for checking in [true, false] {
        let allowed = "match value { &Alias.Both(ref mut x, ref mut y) => { *x = 1; *y = 2; *x + *y } }";
        let found = errors(decl, "value: &mut Pair", allowed, checking);
        assert!(found.is_empty(), "{found:?}");
        let generic = "type Duo<T> is Both(T, T); type Wrapped<T> = Duo<T>;";
        let found = errors(generic, "value: &Duo<Int>", "match value { &Wrapped.Both(_, _) => 1 }", checking);
        assert!(found.is_empty(), "{found:?}");
        // The fallback isolates these errors from exhaustiveness checking.
        for (ty, expression, expected) in [
            ("value: &Pair", "match value { &Pair.Both(_, ref mut y) => { *y = 2; *y }, _ => 0 }", "shared reference"),
            ("value: &mut Pair", "match value { &Other.Both(_, _) => 1, _ => 0 }", "does not select"),
            ("value: &mut Pair", "match value { &Missing.Both(_, _) => 1, _ => 0 }", "Missing"),
        ] {
            let found = errors(decl, ty, expression, checking);
            assert!(found.iter().any(|e| e.contains(expected)), "{expression}: {found:?}");
            assert!(found.iter().all(|e| !e.contains("E0601")), "{found:?}");
        }
    }
}

#[test]
fn module_case_patterns_require_the_exact_declaring_module() {
    use verum_ast::FileId;
    use verum_fast_parser::FastParser;
    use verum_modules::{ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};

    for (prefix, success) in [
        ("library.events", true),
        ("library.events.Event", true),
        ("other.events", false),
        ("other.events.Event", false),
        ("missing.events", false),
    ] {
        let mut registry = ModuleRegistry::new();
        let declaration = "public type Event is Begin | Item(Int);";
        let consumer = format!(
            "fn read(value: library.events.Event) -> Int {{
                match value {{ {prefix}.Begin => 0, {prefix}.Item(n) => n }}
            }}"
        );
        for (id, owner, source) in [
            (0, "library.events", declaration),
            (1, "other.events", declaration),
            (2, "caller", consumer.as_str()),
        ] {
            let file = FileId::new(id);
            let ast = FastParser::new().parse_module_str(source, file).unwrap();
            let path = ModulePath::from_str(owner);
            let id = ModuleId::new(id);
            let exports = extract_exports_from_module(&ast, id, &path).unwrap();
            let mut module = ModuleInfo::new(id, path, ast, file, source.into());
            module.exports = exports;
            registry.register(module);
        }
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path("caller");
        let module = registry.get_by_path("caller").unwrap();
        checker.set_module_registry_direct(registry);
        let mut body = List::new();
        let mut found = checker.with_prepared_module(&module.ast, |checker| {
            body = checker.check_prepared_module_bodies(&module.ast);
        });
        found.extend(body);
        found.extend(checker.take_deferred_errors());
        let found: List<_> = found.iter().chain(checker.diagnostic_sources()).collect();
        if success {
            assert!(found.is_empty(), "{prefix}: {found:?}");
        } else {
            assert!(found.iter().any(|error| {
                matches!(error, verum_types::TypeError::TypeNotFound { .. })
                    || matches!(error, verum_types::TypeError::OtherWithCodeSpanned { code, .. } if code.as_str() == "E400")
            }), "{prefix}: {found:?}");
        }
    }
}
