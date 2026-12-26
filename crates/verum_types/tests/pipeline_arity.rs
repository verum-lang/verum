//! A pipeline applies a callable to one input with the ordinary call obligations.
use verum_ast::{Expr, FunctionParamKind, ItemKind, Literal};
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

fn inspect(source: &str, with_default: bool, verify: impl FnOnce(&[&TypeError])) {
    let mut ast = Parser::new(source).parse_module().unwrap();
    if with_default {
        let ItemKind::Function(function) = &mut ast.items[0].kind else {
            panic!()
        };
        let site = function.params[1].span;
        let FunctionParamKind::Regular { default_value, .. } = &mut function.params[1].kind else {
            panic!()
        };
        *default_value = Some(Expr::literal(Literal::int(4, site)));
    }
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_builtins();
    checker.set_current_module_path("pipes");
    checker.set_current_cog("pipes");
    let mut errors = checker.prepare_module_declarations(&ast);
    errors.extend(
        ast.items
            .iter()
            .filter_map(|item| checker.check_item(item).err()),
    );
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    verify(errors.as_slice());
}

fn check(source: &str, with_default: bool, expected: Option<&str>) {
    inspect(source, with_default, |errors| {
        let Some(target) = expected else {
            assert!(errors.is_empty(), "{source}: {errors:?}");
            return;
        };
        let [TypeError::OtherWithCodeSpanned { code, span, msg }] = errors else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(code.as_str(), "E102");
        assert!(msg.contains("Pipeline supplies one argument"));
        assert_eq!(
            source[span.start as usize..span.end as usize].trim_matches(['(', ')']),
            target.trim_matches(['(', ')'])
        );
    });
}

#[test]
fn free_functions_and_closures_need_one_input() {
    for (decl, target) in [
        ("fn skip() -> Int { 42 }", "skip"),
        ("fn combine(x: Int, y: Int) -> Int { x + y }", "combine"),
        ("", "(|x: Int, y: Int| x + y)"),
        ("", "(|| 42)"),
    ] {
        check(
            &format!("{decl} fn run() -> Int {{ 3 |> {target} }}"),
            false,
            Some(target),
        );
    }
    check(
        "fn twice(x: Int) -> Int { x * 2 } fn run() -> Int { 3 |> (|x: Int| x + 7) |> twice }",
        false,
        None,
    );
}

#[test]
fn defaults_belong_only_to_the_declared_function() {
    let decl = "fn combine(x: Int, y: Int) -> Int { x + y }";
    check(
        &format!("{decl} fn run() -> Int {{ 3 |> combine }}"),
        true,
        None,
    );
    check(
        &format!("{decl} fn run() -> Int {{ let combine = |x: Int, y: Int| x + y; 3 |> combine }}"),
        true,
        Some("combine"),
    );
}

#[test]
fn the_selected_callable_requires_its_own_context() {
    let declarations = "context Gate { fn ping(); }
        fn gated(x: Int) -> Int using [Gate] { Gate.ping(); x }";
    for target in ["gated", "callback"] {
        let parameter = if target == "callback" {
            "callback: fn(Int) -> Int using [Gate]"
        } else {
            ""
        };
        for call in [format!("{target}(3)"), format!("3 |> {target}")] {
            let head = format!("{declarations} fn run({parameter}) -> Int");
            check(&format!("{head} using [Gate] {{ {call} }}"), false, None);
            let denied = format!("{head} {{ {call} }}");
            inspect(&denied, false, |errors| {
                let [TypeError::MissingContext { context, span }] = errors else {
                    panic!("{denied}: {errors:?}");
                };
                assert_eq!(context.as_str().rsplit('.').next(), Some("Gate"));
                assert_eq!(&denied[span.start as usize..span.end as usize], call);
            });
        }
    }
    check(
        &format!("{declarations} fn run() -> Int {{ let gated = |x: Int| x; 3 |> gated }}"),
        false,
        None,
    );
}

#[test]
fn ownership_follows_the_parameter_even_inside_another_call() {
    let head = "type affine Token is { value: Int };
        fn consume(token: Token) -> Int { token.value }
        fn observe(token: &Token) -> Int { token.value }
        fn id(x: Int) -> Int { x }
        fn run(t: Token) -> Int";
    for first in ["observe(t)", "t |> observe"] {
        check(
            &format!("{head} {{ id({first}); consume(t) }}"),
            false,
            None,
        );
    }
    for first in ["consume(t)", "t |> consume"] {
        let source = format!("{head} {{ id({first}); consume(t) }}");
        inspect(&source, false, |errors| {
            let [
                TypeError::MovedValueUsed {
                    name,
                    moved_at,
                    used_at,
                },
            ] = errors
            else {
                panic!("{source}: {errors:?}");
            };
            assert_eq!(name.as_str(), "t");
            assert_eq!(&source[moved_at.start as usize..moved_at.end as usize], "t");
            assert_eq!(&source[used_at.start as usize..used_at.end as usize], "t");
            assert!(moved_at.end < used_at.start);
        });
    }
}

#[test]
fn a_shared_input_cannot_grant_write_access() {
    for call in ["write(r)", "r |> write"] {
        let source = format!("fn write(x: &mut Int) {{ *x = 3; }} fn run(r: &Int) {{ {call}; }}");
        inspect(&source, false, |errors| {
            assert!(
                matches!(errors, [TypeError::Mismatch { .. }]),
                "{source}: {errors:?}"
            );
        });
        check(&source.replace("r: &Int", "r: &mut Int"), false, None);
    }
}
