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

#[test]
fn repeated_arity_requires_the_same_application_in_this_analysis() {
    use verum_types::{TypeApplicationArity, TypeError};

    let source = format!("{PAIR}fn take(p: Pair<Int>) {{}}");
    let module = verum_fast_parser::Parser::new(&source)
        .parse_module()
        .unwrap();
    let mut checker = TypeChecker::new();
    let declarations = checker.prepare_module_declarations(&module);
    let [TypeError::TypeArgumentCount(first)] = declarations.as_slice() else {
        panic!("{declarations:?}");
    };
    let item = &module.items[1];
    assert_eq!(
        &source[first.span.start as usize..first.span.end as usize],
        "Pair<Int>"
    );
    assert!(checker.body_diagnostic(item, &declarations).is_none());
    let mut other_file = first.span;
    other_file.file_id = verum_ast::FileId::new(91);
    for (constructor, expected, supplied, span) in [
        ("other.Pair", first.expected, first.supplied, first.span),
        (first.constructor.as_str(), 3, first.supplied, first.span),
        (first.constructor.as_str(), first.expected, 4, first.span),
        (
            first.constructor.as_str(),
            first.expected,
            first.supplied,
            other_file,
        ),
    ] {
        let different = TypeError::TypeArgumentCount(TypeApplicationArity {
            constructor: constructor.into(),
            expected,
            supplied,
            span,
        });
        assert!(matches!(
            checker.body_diagnostic(item, &[different]),
            Some(TypeError::TypeArgumentCount(error)) if &error == first
        ));
    }
    // A code and source position alone do not identify a failed application.
    let unrelated = TypeError::OtherWithCodeSpanned {
        code: "E407".into(),
        msg: first.to_string().into(),
        span: first.span,
    };
    assert!(checker.body_diagnostic(item, &[unrelated]).is_some());
    assert!(checker.body_diagnostic(item, &[]).is_some());
}

#[test]
fn staged_checks_keep_each_application_and_the_independent_body_error() {
    let source = format!(
        "{PAIR}type Broken is {{ p: Pair<Int> }};\n\
         fn first(p: Pair<Int>) {{}} fn second(p: Pair<Int>) {{}}\n\
         fn extra(p: Pair<Int, Text, Bool>) {{}}\n\
         fn local() {{ let p: Pair<Int> = Pair {{ a: 1, b: 2 }}; }}\n\
         fn independent() -> Int {{ false }}"
    );
    let compiler = verum_fast_parser::Parser::new(&source)
        .parse_module()
        .unwrap();
    let editor = verum_parser::Parser::new(&source).parse_module().unwrap();
    for module in [compiler, editor] {
        for assembled in [false, true] {
            let mut checker = TypeChecker::new();
            let mut errors = checker.prepare_module_types(&module);
            errors.extend(if assembled {
                checker.prepare_module_values(&module)
            } else {
                checker.register_module_functions(&module)
            });
            let declarations = errors.len();
            for item in &module.items {
                if let Some(error) =
                    checker.body_diagnostic(item, &errors.as_slice()[..declarations])
                {
                    errors.push(error);
                }
            }
            errors.extend(checker.take_deferred_errors());
            let all: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
            assert_eq!(all.len(), 6, "{all:?}");
            for (at, _) in source.match_indices("Pair<").skip(1) {
                let end = at + source[at..].find('>').unwrap() + 1;
                assert_eq!(
                    all.iter()
                        .filter(|error| {
                            let span = error.span();
                            span.start as usize == at
                                && span.end as usize == end
                                && error.to_diagnostic().code() == Some("E407")
                        })
                        .count(),
                    1,
                    "{at}..{end} in {all:?}"
                );
            }
            assert!(
                all.iter().any(|error| {
                    error.to_diagnostic().code() == Some("E400")
                        && error.span().start as usize == source.find("false").unwrap()
                }),
                "{all:?}"
            );
        }
    }
}
