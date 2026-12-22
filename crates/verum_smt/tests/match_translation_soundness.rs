//! The proof translator must represent each branch exactly or decline the goal.
use verum_ast::{
    Expr, ExprKind, Ident, Literal, MatchArm, Pattern, PatternKind, Span, VariantPatternData,
    ty::{Path, PathSegment},
};
use verum_common::{Heap, List, Text};
use verum_smt::{Context, TranslationError, Translator};
use z3::ast::{Ast, Dynamic, Int};

fn boolean(value: bool) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::bool(value, Span::dummy())),
        Span::dummy(),
    )
}

fn integer(n: i128) -> Expr {
    Expr::new(
        ExprKind::Literal(Literal::int(n, Span::dummy())),
        Span::dummy(),
    )
}

fn ident(name: &str) -> Ident {
    Ident::new(Text::from(name), Span::dummy())
}

fn case(pattern: Pattern, body: Expr) -> MatchArm {
    MatchArm::new(pattern, None, Heap::new(body), Span::dummy())
}

fn branch<const N: usize>(input: Expr, arms: [MatchArm; N]) -> Expr {
    Expr::new(
        ExprKind::Match {
            expr: Heap::new(input),
            arms: List::from_iter(arms),
        },
        Span::dummy(),
    )
}

fn variant(owner: &str, tag: &str) -> Path {
    Path::new(
        List::from_iter([
            PathSegment::Name(ident(owner)),
            PathSegment::Name(ident(tag)),
        ]),
        Span::dummy(),
    )
}

fn unit_case(owner: &str, tag: &str, value: bool) -> MatchArm {
    case(
        Pattern::new(
            PatternKind::Variant {
                path: variant(owner, tag),
                data: None,
            },
            Span::dummy(),
        ),
        boolean(value),
    )
}

fn evaluate(translator: &Translator<'_>, expr: &Expr) -> bool {
    translator
        .translate_expr(expr)
        .unwrap()
        .as_bool()
        .unwrap()
        .simplify()
        .as_bool()
        .unwrap()
}

fn unsupported(translator: &Translator<'_>, expr: &Expr, reason: &str) {
    let error = translator.translate_expr(expr).unwrap_err();
    assert!(
        matches!(&error, TranslationError::UnsupportedExpr(_)),
        "{error}"
    );
    assert!(error.to_string().contains(reason), "{error}");
}

#[test]
fn literal_cases_preserve_order_fallback_and_nested_boolean_matches() {
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let span = Span::dummy();
    for input in [false, true] {
        let bool_match = branch(
            boolean(input),
            [
                case(Pattern::literal(Literal::bool(true, span)), boolean(false)),
                case(Pattern::literal(Literal::bool(false, span)), boolean(true)),
            ],
        );
        assert_eq!(evaluate(&translator, &bool_match), !input);
        for n in [0, 4] {
            let zero = Pattern::literal(Literal::int(0, span));
            let expr = branch(
                integer(n),
                [
                    case(
                        Pattern::new(PatternKind::Paren(Heap::new(zero.clone())), span),
                        bool_match.clone(),
                    ),
                    case(zero, boolean(true)),
                    case(Pattern::wildcard(span), boolean(false)),
                ],
            );
            assert_eq!(evaluate(&translator, &expr), n == 0 && !input);
        }
    }
}

#[test]
fn payload_and_identifier_bindings_cannot_capture_an_outer_hypothesis() {
    let ctx = Context::new();
    let mut translator = Translator::new(&ctx);
    translator.bind(Text::from("value"), Dynamic::from_ast(&Int::from_i64(9)));
    let span = Span::dummy();
    for name in ["value", "inner"] {
        let binder = Pattern::ident(ident(name), false, span);
        let body = Expr::ident(ident(name));
        let direct = branch(integer(0), [case(binder.clone(), body.clone())]);
        unsupported(&translator, &direct, "lexical scope");
        let payload = Pattern::new(
            PatternKind::Variant {
                path: variant("CheckedResult", "Ok"),
                data: Some(VariantPatternData::Tuple(List::from_iter([binder]))),
            },
            span,
        );
        let expr = branch(
            integer(0),
            [
                case(
                    Pattern::new(PatternKind::Paren(Heap::new(payload)), span),
                    body,
                ),
                case(Pattern::wildcard(span), integer(9)),
            ],
        );
        unsupported(&translator, &expr, "payload");
    }
}

#[test]
fn guard_range_and_dependent_obligations_cannot_disappear() {
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let span = Span::dummy();
    let wildcard = Pattern::wildcard(span);
    let mut guarded = case(Pattern::literal(Literal::int(1, span)), boolean(true));
    guarded.guard = Some(Heap::new(boolean(false)));
    let expr = branch(
        integer(1),
        [guarded, case(wildcard.clone(), boolean(false))],
    );
    unsupported(&translator, &expr, "guarded match");
    let range = Pattern::new(
        PatternKind::Range {
            start: Some(Heap::new(Literal::int(0, span))),
            end: Some(Heap::new(Literal::int(2, span))),
            inclusive: true,
        },
        span,
    );
    let expr = branch(
        integer(1),
        [
            case(range, boolean(false)),
            case(wildcard.clone(), boolean(true)),
        ],
    );
    unsupported(&translator, &expr, "match pattern");
    let mut dependent = case(wildcard, boolean(true));
    dependent.with_clause = Some(List::from_iter([boolean(false)]));
    unsupported(
        &translator,
        &branch(integer(0), [dependent]),
        "dependent obligations",
    );
}

#[test]
fn registered_variant_coverage_is_tied_to_the_scrutinee_sort() {
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let span = Span::dummy();
    let input = Expr::new(ExprKind::Path(variant("Two", "First")), span);
    let both = [
        unit_case("Two", "First", true),
        unit_case("Two", "Last", false),
    ];
    unsupported(
        &translator,
        &branch(input.clone(), both.clone()),
        "not registered",
    );
    for owner in ["Two", "Other"] {
        translator.register_variant_type(owner, ["First".to_owned(), "Last".to_owned()].into());
    }
    assert!(evaluate(&translator, &branch(input.clone(), both.clone())));
    unsupported(&translator, &branch(integer(0), both), "scrutinee type");
    unsupported(
        &translator,
        &branch(
            input.clone(),
            [
                unit_case("Other", "First", false),
                case(Pattern::wildcard(span), boolean(true)),
            ],
        ),
        "scrutinee type",
    );
    unsupported(
        &translator,
        &branch(
            input.clone(),
            [
                unit_case("Two", "Missing", false),
                case(Pattern::wildcard(span), boolean(true)),
            ],
        ),
        "not registered",
    );
    unsupported(
        &translator,
        &branch(
            input,
            [
                unit_case("Two", "First", true),
                unit_case("Two", "First", true),
            ],
        ),
        "not known to be exhaustive",
    );
}

#[test]
fn missing_cases_and_incompatible_sorts_are_errors_not_synthetic_results() {
    let ctx = Context::new();
    let translator = Translator::new(&ctx);
    let span = Span::dummy();
    let zero = Pattern::literal(Literal::int(0, span));
    let incomplete = branch(integer(2), [case(zero.clone(), boolean(true))]);
    unsupported(&translator, &incomplete, "not known to be exhaustive");
    for expr in [
        branch(
            boolean(false),
            [
                case(zero.clone(), boolean(true)),
                case(Pattern::wildcard(span), boolean(false)),
            ],
        ),
        branch(
            integer(0),
            [
                case(zero, integer(1)),
                case(Pattern::wildcard(span), boolean(true)),
            ],
        ),
    ] {
        assert!(matches!(
            translator.translate_expr(&expr),
            Err(TranslationError::TypeMismatch(_))
        ));
    }
}

#[test]
fn reflection_refuses_an_identifier_case_instead_of_resolving_an_outer_parameter() {
    use verum_smt::expr_to_smtlib::expr_to_smtlib;
    let span = Span::dummy();
    for name in ["value", "inner"] {
        let expr = branch(
            Expr::ident(ident("x")),
            [case(
                Pattern::ident(ident(name), false, span),
                Expr::ident(ident(name)),
            )],
        );
        let error = expr_to_smtlib(&expr).unwrap_err();
        assert!(error.to_string().contains("lexical scope"), "{error}");
    }
    let expr = branch(integer(1), [case(Pattern::wildcard(span), boolean(true))]);
    assert_eq!(expr_to_smtlib(&expr).unwrap(), "true");
}

#[test]
fn reflection_needs_a_matching_declaration_and_an_exact_payload_projection() {
    use verum_smt::expr_to_smtlib::{ReflectionTypeEnv, expr_to_smtlib_env};
    let mut env = ReflectionTypeEnv::default();
    env.bindings.insert("x".into(), "Outcome".into());
    env.variants.insert(
        "Outcome".into(),
        [
            ("Ok".into(), ["Int".into()].into()),
            ("Fail".into(), [].into()),
        ]
        .into(),
    );
    let translate = |expr: &Expr| expr_to_smtlib_env(expr, &env, &mut Default::default());
    let span = Span::dummy();
    let input = Expr::ident(ident("x"));
    let payload_case = |owner: &str, name: &str| {
        let binder = Pattern::ident(ident(name), false, span);
        case(
            Pattern::new(
                PatternKind::Variant {
                    path: variant(owner, "Ok"),
                    data: Some(VariantPatternData::Tuple(List::from_iter([binder]))),
                },
                span,
            ),
            Expr::ident(ident(name)),
        )
    };
    let empty_case = || {
        case(
            Pattern::new(
                PatternKind::Variant {
                    path: variant("Outcome", "Fail"),
                    data: None,
                },
                span,
            ),
            integer(0),
        )
    };
    for name in ["value", "inner"] {
        let exact = branch(input.clone(), [payload_case("Outcome", name), empty_case()]);
        let term = translate(&exact).unwrap();
        assert!(term.contains("(Verum!payload!Outcome!Ok!0 x)"), "{term}");
        assert!(!term.contains(name), "{term}");

        // A plain block must not hide the projected name. A nested scope
        // without a checked lexical substitution must not expose the outer one.
        let mut wrapped = payload_case("Outcome", name);
        let tail = verum_ast::Block::new(List::new(), Some(wrapped.body.clone()), span);
        wrapped.body = Heap::new(Expr::new(ExprKind::Block(tail), span));
        assert_eq!(
            translate(&branch(input.clone(), [wrapped, empty_case()])).unwrap(),
            term
        );
        let mut nested = payload_case("Outcome", name);
        nested.body = Heap::new(branch(
            input.clone(),
            [case(Pattern::wildcard(span), Expr::ident(ident(name)))],
        ));
        assert!(translate(&branch(input.clone(), [nested, empty_case()])).is_err());
    }
    let wrong_owner = branch(
        input.clone(),
        [payload_case("Other", "value"), empty_case()],
    );
    assert!(translate(&wrong_owner).is_err());
    let missing_payload = branch(
        input.clone(),
        [
            unit_case("Outcome", "Ok", true),
            unit_case("Outcome", "Fail", false),
        ],
    );
    assert!(translate(&missing_payload).is_err());
    assert!(translate(&branch(input.clone(), [empty_case()])).is_err());
    let mut guarded = payload_case("Outcome", "value");
    guarded.guard = Some(Heap::new(boolean(false)));
    assert!(translate(&branch(input, [guarded, empty_case()])).is_err());
}

#[test]
fn an_empty_block_never_supplies_a_proof() {
    let ctx = Context::new();
    let span = Span::dummy();
    let empty = Expr::new(ExprKind::Block(verum_ast::Block::empty(span)), span);
    let expr = branch(integer(0), [case(Pattern::wildcard(span), empty)]);
    unsupported(&Translator::new(&ctx), &expr, "block");
    assert!(verum_smt::expr_to_smtlib::expr_to_smtlib(&expr).is_err());
}
