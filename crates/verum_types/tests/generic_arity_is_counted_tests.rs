//! Brackets apply a type constructor. Count its arguments after filling
//! declared trailing defaults. A bare constructor may occupy a higher kind.

use verum_common::List;
use verum_types::infer::TypeChecker;

const PAIR: &str = "type Pair<A, B> is { a: A, b: B };\n";

fn check(code: &str, expected: Option<(&str, &str)>) {
    let compiler = verum_fast_parser::Parser::new(code).parse_module().unwrap();
    let editor = verum_parser::Parser::new(code).parse_module().unwrap();
    for (parser, module) in [("compiler", compiler), ("editor", editor)] {
        let mut checker = TypeChecker::new();
        let mut bodies = List::new();
        let mut errors = checker.with_prepared_module(&module, |checker| {
            bodies = checker.check_prepared_module_bodies(&module);
        });
        errors.extend(bodies);
        errors.extend(checker.take_deferred_errors());
        let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
        let Some((error_code, message)) = expected else {
            assert!(errors.is_empty(), "{parser}: {code}\n{errors:?}");
            continue;
        };
        assert_eq!(errors.len(), 1, "{parser}: {code}\n{errors:?}");
        let diagnostic = errors[0].to_diagnostic();
        assert_eq!(diagnostic.code(), Some(error_code), "{parser}: {code}");
        assert!(
            diagnostic.message().contains(message),
            "{parser}: {code}\n{diagnostic:?}"
        );
    }
}

const TOO_FEW: (&str, &str) = ("E407", "takes 2 type argument(s), but 1 was supplied");

#[test]
fn too_few_type_arguments_in_a_let_annotation_is_refused() {
    check(
        &format!("{PAIR}fn main() {{ let p: Pair<Int> = Pair {{ a: 1, b: 2 }}; }}"),
        Some(TOO_FEW),
    );
}

#[test]
fn too_few_type_arguments_in_a_signature_is_refused() {
    check(
        &format!("{PAIR}fn take(p: Pair<Int>) -> Int {{ 0 }}"),
        Some(TOO_FEW),
    );
}

#[test]
fn too_many_type_arguments_is_still_refused() {
    check(
        &format!("{PAIR}fn take(p: Pair<Int, Text, Bool>) -> Int {{ 0 }}"),
        Some(("E407", "takes 2 type argument(s), but 3 were supplied")),
    );
}

#[test]
fn the_right_number_of_type_arguments_is_accepted() {
    check(
        &format!("{PAIR}fn take(p: Pair<Int, Text>) -> Int {{ p.a }}"),
        None,
    );
}

#[test]
fn a_bare_constructor_name_is_not_an_application() {
    check(
        &format!(
            "{PAIR}type Holder<F<_, _>> is {{ f: F<Int, Text> }};\n\
             fn take(p: Holder<Pair>) {{}}"
        ),
        None,
    );
}

#[test]
fn the_arity_diagnostic_carries_a_code() {
    check(
        &format!("{PAIR}type Bad is {{ p: Pair<Int> }};"),
        Some(TOO_FEW),
    );
}

#[test]
fn only_a_declared_default_fills_the_missing_slot() {
    const DEFAULTED: &str = "type Pair<A, B = Text> is { a: A, b: B };\n";
    check(
        &format!("{DEFAULTED}fn take(p: Pair<Int>) -> Text {{ p.b }}"),
        None,
    );
    check(
        &format!("{DEFAULTED}fn take(p: Pair<Int>) -> Bool {{ p.b }}"),
        Some(("E400", "expected 'Bool', found 'Text'")),
    );
}
