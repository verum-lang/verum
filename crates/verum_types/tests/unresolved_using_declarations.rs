//! Signature failure and standalone body validation are independent entry points.
use verum_ast::ItemKind;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

fn check(source: &str, assembled: bool, coincident: bool) -> List<TypeError> {
    let mut module = Parser::new(source).parse_module().expect("valid program");
    if coincident {
        let span = module.items[0].span;
        for item in &mut module.items {
            if let ItemKind::Function(function) = &mut item.kind {
                function.span = span;
                for ctx in &mut function.contexts {
                    ctx.path.span = span;
                }
                item.span = span;
            }
        }
    }
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("ownerprobe.main");
    checker.register_primitives();
    assert!(checker.prepare_module_types(&module).is_empty());
    let mut errors = if assembled {
        checker.prepare_module_values(&module)
    } else {
        checker.register_module_functions(&module)
    };
    let declarations = errors.len();
    for item in &module.items {
        if let Some(error) = checker.body_diagnostic(item, &errors.as_slice()[..declarations]) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    // An independent request to check a rejected declaration still fails.
    if let Some(first) = module.items.first()
        && matches!(first.kind, ItemKind::Function(_))
        && !errors.is_empty()
    {
        assert!(matches!(
            checker.check_item(first),
            Err(TypeError::UndefinedContext { .. })
        ));
    }
    errors
}

#[test]
fn unknown_using_reports_one_error_per_declaration_and_keeps_other_bodies() {
    for assembled in [true, false] {
        let input = "fn need() using [MissingConsumerContext] {} fn main() {}";
        let errors = check(input, assembled, false);
        if let TypeError::UndefinedContext { span, .. } = &errors[0] {
            assert_eq!(
                &input[span.start as usize..span.end as usize],
                "MissingConsumerContext"
            );
        }
        assert!(
            matches!(errors.as_slice(), [TypeError::UndefinedContext{name,..}] if name.as_str()=="MissingConsumerContext"),
            "{errors:?}"
        );
        let errors = check(
            "fn one() using [MissingAlpha] {} fn two() using [MissingAlpha] {} fn three() using [MissingBeta] {} fn unrelated() -> Int { false }",
            assembled,
            false,
        );
        let names: List<_> = errors
            .iter()
            .filter_map(|error| match error {
                TypeError::UndefinedContext { name, span } => Some((name.as_str(), *span)),
                _ => None,
            })
            .collect();
        assert_eq!(names.len(), 3, "{errors:?}");
        assert_eq!(names[0].0, "MissingAlpha");
        assert_eq!(names[1].0, "MissingAlpha");
        assert_ne!(names[0].1, names[1].1);
        assert_eq!(names[2].0, "MissingBeta");
        assert_eq!(
            errors.len(),
            4,
            "unrelated body must still be checked: {errors:?}"
        );
    }
}

#[test]
fn equal_synthetic_spans_do_not_collapse_contexts_or_hide_valid_headers() {
    for assembled in [true, false] {
        let errors = check(
            "fn one() using [MissingAlpha] {} fn two() using [MissingBeta] {} fn bad_body() -> Int { false }",
            assembled,
            true,
        );
        let names: List<Text> = errors
            .iter()
            .filter_map(|error| match error {
                TypeError::UndefinedContext { name, .. } => Some(name.clone()),
                _ => None,
            })
            .collect();
        assert_eq!(
            names.as_slice(),
            &[Text::from("MissingAlpha"), Text::from("MissingBeta")]
        );
        assert_eq!(errors.len(), 3, "{errors:?}");
    }
}

#[test]
fn a_resolved_using_still_checks_the_body() {
    for assembled in [true, false] {
        let errors = check(
            "context AuditSink {} fn valid() using [AuditSink] {} fn invalid() -> Int using [AuditSink] { false }",
            assembled,
            false,
        );
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert!(
            !matches!(errors[0], TypeError::UndefinedContext { .. }),
            "{errors:?}"
        );
    }
}

#[test]
fn editor_checks_every_item_and_preserves_a_new_missing_context() {
    let source = "fn first() using [MissingContext] {} fn independent() -> Int { false }";
    let module = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.set_current_module_path("ownerprobe.main");
    checker.register_primitives();
    let declarations = checker.prepare_module_declarations(&module);
    assert_eq!(declarations.len(), 1, "{declarations:?}");
    assert!(
        checker
            .body_diagnostic(&module.items[0], &declarations)
            .is_none()
    );
    assert!(
        checker
            .body_diagnostic(&module.items[1], &declarations)
            .is_some()
    );
    assert!(checker.body_diagnostic(&module.items[0], &[]).is_some());
}
