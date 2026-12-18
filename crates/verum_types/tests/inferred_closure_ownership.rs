//! A lambda input may receive its final type only after ownership analysis.
use verum_ast::Span;
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

#[derive(Debug, PartialEq, Eq)]
enum Failure {
    Reuse(Span, Span),
    Loop,
    Unconsumed,
}

fn check(source: &str) -> List<Failure> {
    let ast = Parser::new(source).parse_module().expect("valid source");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("callables");
    checker.set_current_cog("callables");
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(
        ast.items
            .iter()
            .filter_map(|item| checker.check_item(item).err()),
    );
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| match error {
            TypeError::MovedValueUsed {
                moved_at, used_at, ..
            } => Failure::Reuse(*moved_at, *used_at),
            TypeError::AffineValueInLoop { .. } => Failure::Loop,
            TypeError::LinearNotConsumed { .. } => Failure::Unconsumed,
            other => panic!("{source}: {other:?}"),
        })
        .collect()
}

fn program(mode: &str, annotation: &str, body: &str) -> verum_common::Text {
    format!(
        r#"
        type {mode} Token is {{ value: Int }};
        fn take(x: Token) -> Int {{ x.value }}
        fn probe(flag: Bool) -> Int {{
            let f = |value{annotation}| {{ {body} }};
            f(Token {{ value: 73 }})
        }}
    "#
    )
    .into()
}

fn repeated(source: &str) {
    let errors = check(source);
    let [Failure::Reuse(first, second)] = errors.as_slice() else {
        panic!("{source}: {errors:?}")
    };
    assert!(first.end <= second.start, "{source}: {errors:?}");
    for site in [first, second] {
        assert_eq!(&source[site.start as usize..site.end as usize], "value");
    }
}

#[test]
fn call_inference_keeps_the_first_and_repeated_move_locations() {
    for annotation in ["", ": Token"] {
        repeated(&program("affine", annotation, "take(value); take(value)"));
        let legal = program("affine", annotation, "take(value)");
        assert!(check(&legal).is_empty());
        let copied = program("", annotation, "take(value); take(value)");
        assert!(check(&copied).is_empty());
    }
}

#[test]
fn invocation_after_the_body_can_supply_an_affine_or_unrestricted_type() {
    let body = "let first = value; let second = value; 73";
    repeated(&program("affine", "", body));
    assert!(check(&program("", "", body)).is_empty());
    repeated(
        r#"
        type affine Token is {value: Int};
        type Owner is {token: Token};
        fn take(x: Owner) -> Int {x.token.value}
        fn probe() -> Int {
            let f = |value| { take(value); take(value) };
            f(Owner{token:Token{value:73}})
        }
    "#,
    );
}

#[test]
fn lexical_scopes_and_control_flow_keep_independent_consumption() {
    for annotation in ["", ": Token"] {
        for body in [
            "if flag {take(value)} else {take(value)}",
            "{ let value = 1; value + value }; take(value)",
        ] {
            assert!(
                check(&program("affine", annotation, body)).is_empty(),
                "{body}"
            );
        }
        let body = "for i in [1,2] { take(value); } 73";
        assert_eq!(
            check(&program("affine", annotation, body)).as_slice(),
            [Failure::Loop]
        );
        assert!(check(&program("", annotation, body)).is_empty());
    }
}

#[test]
fn linear_inputs_require_consumption_on_every_reachable_path() {
    for annotation in ["", ": Token"] {
        for body in [
            "73",
            "if flag {take(value)} else {73}",
            "if flag {return 73;} take(value)",
        ] {
            let source = program("linear", annotation, body);
            assert_eq!(check(&source).as_slice(), [Failure::Unconsumed], "{source}");
        }
        let all = program(
            "linear",
            annotation,
            "if flag {take(value)} else {take(value)}",
        );
        assert!(check(&all).is_empty());
    }
}

#[test]
fn transfers_rebind_the_move_obligation_at_the_destination() {
    for body in [
        "let value = value; let first = value; let second = value; 73",
        "let saved = value; let first = saved; let second = saved; 73",
        "let saved = value; let first = saved; take(saved)",
    ] {
        let bad = program("affine", "", body);
        assert!(
            matches!(check(&bad).as_slice(), [Failure::Reuse(_, _)]),
            "{bad}"
        );
        let ordinary = program("", "", body);
        assert!(check(&ordinary).is_empty(), "{ordinary}");
    }
    assert!(check(&program("affine", "", "let saved = value; take(saved)")).is_empty());
    assert_eq!(
        check(&program("linear", "", "let saved = value; 73")).as_slice(),
        [Failure::Unconsumed]
    );
}
