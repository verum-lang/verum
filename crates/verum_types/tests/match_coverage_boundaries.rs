//! Conditional arms must not disable source match coverage checking.
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(declarations: &str, parameter: &str, expression: &str, checking: bool) -> Vec<String> {
    let function = if checking {
        format!("fn probe({parameter}) -> Int {{{expression}}}")
    } else {
        format!("fn probe({parameter}) {{let result = {expression};}}")
    };
    let source = format!("{declarations} {function}");
    let ast = Parser::new(&source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let declarations = checker.prepare_module_declarations(&ast);
    assert!(declarations.is_empty(), "{declarations:?}");
    let mut errors = Vec::new();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}"));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| format!("{error:?}")),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.is_error())
            .map(|diagnostic| format!("{:?} {}", diagnostic.code(), diagnostic.message())),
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
