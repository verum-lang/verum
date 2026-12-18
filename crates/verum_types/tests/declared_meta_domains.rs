use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    let ast = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&ast)
        .into_iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| format!("{error:?}").into()),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|error| format!("{error:?}").into()),
    );
    errors
}

#[test]
fn a_named_value_domain_survives_function_and_implementation_scopes() {
    let source = r#"
type Projector<k: meta USize {k > 0}> is { public tag: Int };
implement<k: meta USize {k > 0}> Projector<k> {
    fn complement(&self) -> Projector<k> { Projector {tag: self.tag} }
}
fn retain<n: meta USize {n > 0}>(value: Projector<n>) -> Projector<n> { value }
"#;
    let errors = errors(source);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn all_declared_subject_spellings_share_the_same_domain() {
    for spelling in ["n", "it", "self"] {
        let source = format!(
            r#"
type Positive<n: meta USize {{n > 0}}> is {{ tag: Int }};
fn accept<n: meta USize {{{spelling} > 1}}>(value: Positive<n>) {{}}
"#
        );
        let errors = errors(&source);
        assert!(errors.is_empty(), "{spelling}: {errors:?}");
    }
}

#[test]
fn a_declared_name_does_not_discharge_a_stronger_or_unsupported_domain() {
    for required in ["n > 1", "opaque_predicate(n)", "n > another"] {
        let source = format!(
            r#"
type Restricted<n: meta USize {{{required}}}> is {{ tag: Int }};
fn refused<n: meta USize {{n > 0}}>(value: Restricted<n>) {{}}
"#
        );
        let errors = errors(&source);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("declared value domain")),
            "{required}: {errors:?}"
        );
    }
}

#[test]
fn constants_must_satisfy_the_named_predicate() {
    for subject in ["n", "it", "self"] {
        let source = format!(
            r#"
type Positive<n: meta USize {{{subject} > 0}}> is | Item(Int);
fn accept(value: Positive<1>) {{}}
"#
        );
        let found = errors(&source);
        assert!(found.is_empty(), "{subject}: {found:?}");
        let wrong = source.replace("Positive<1>", "Positive<0>");
        let errors = errors(&wrong);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("declared value domain")
                    || error.contains("MetaRefinementViolation")),
            "{errors:?}"
        );
    }
}

#[test]
fn an_alias_retains_its_own_refinement_subject() {
    let valid = r#"
type Positive is USize {it > 0};
type Wrapped<n: meta Positive> is | Item(Int);
fn accept<n: meta USize {n > 1}>(value: Wrapped<n>) {}
"#;
    let found = errors(valid);
    assert!(found.is_empty(), "{found:?}");
    let bad = valid.replace("it > 0", "n > 0");
    let found = errors(&bad);
    assert!(
        found
            .iter()
            .any(|error| error.contains("declared value domain")),
        "{found:?}"
    );
}

#[test]
fn interval_operations_require_the_declared_domain_and_arity() {
    let source = |body: &str| format!("type I is @builtin_interval; {body}");
    let valid = source("fn test(x: I) -> Bool { @builtin_interval_eq(@builtin_interval_rev(x), @builtin_i1) }");
    let found = errors(&valid);
    assert!(found.is_empty(), "{found:?}");
    for body in [
        "fn test() -> I { 17 }",
        "fn test() -> I { @builtin_interval_rev(17) }",
        "fn test() -> Bool { @builtin_interval_eq(true, @builtin_i1) }",
        "fn test() -> Int { @builtin_interval_join(@builtin_i0, @builtin_i1) }",
        "type Coordinate is { point: Int }; fn test(x: Coordinate) -> I { @builtin_interval_meet(x, @builtin_i0) }",
        "fn test() -> I { @builtin_interval_rev() }",
        "fn test() -> I { @builtin_interval_rev }",
        "fn test() -> I { @builtin_i0(1) }",
    ] {
        assert!(!errors(&source(body)).is_empty(), "accepted {body}");
    }
}

#[test]
fn cubical_elimination_rejects_forged_values_and_invalid_arity() {
    for source in [
        "fn bad() -> Int { @builtin_unglue(37) }",
        "fn bad() -> Int { @builtin_unglue() }",
        "fn bad() -> Int { @builtin_unglue }",
        "fn bad() -> Int { @builtin_unglue(1, 2) }",
        "fn bad() -> Int { @builtin_unglue(no_such_argument) }",
        "type Glue is { value: Int }; fn bad(x: Glue) -> Int { @builtin_unglue(x) }",
        "type Glue<A> is { value: A }; fn bad(x: Glue<Int>) -> Int { @builtin_unglue(x) }",
        "type Bad<A> is @builtin_glue;",
        "type Bad<A>(i: Int, t: fn(Int) -> Type, e: fn(Int) -> A) is @builtin_glue;",
        "type I is @builtin_interval; type Bad<A>(i: I, t: Int, e: Int) is @builtin_glue;",
        "type I is @builtin_interval; type Bad<A>(i: I, t: fn(I) -> Bool, e: fn(I) -> A) is @builtin_glue;",
        "type I is @builtin_interval; type Bad<A>(i: I, t: fn(I) -> Type, e: fn(Int) -> A) is @builtin_glue;",
        "type Bad(x: Int, y: Int, z: Int) is @builtin_glue;",
    ] {
        assert!(!errors(source).is_empty(), "accepted {source}");
    }
    let ordinary = "type Glue is { value: Int }; fn unglue(x: Glue) -> Int { x.value }";
    assert!(errors(ordinary).is_empty());
}

#[test]
fn glue_equivalence_family_uses_its_own_bound_point_and_carrier() {
    let declaration = |codomain: &str| {
        format!(
            "type I is @builtin_interval;
             type Rel<X, Y> is {{ forward: fn(X) -> Y, inverse: fn(Y) -> X }};
             type Join<B>(face: I, fibre: pure fn(I) -> Type, evidence: fn(j: I) -> {codomain}) is @builtin_glue;"
        )
    };
    let valid = declaration("Rel<fibre(j), B>");
    let found = errors(&valid);
    assert!(found.is_empty(), "{found:?}");
    let impure = errors(&valid.replace("pure fn(I)", "fn(I)"));
    assert!(
        impure
            .iter()
            .any(|e| e.contains("InvalidCubicalDeclaration")),
        "{impure:?}"
    );
    for codomain in [
        "Bool",
        "UnboundRelation<fibre(j), B>",
        "Rel<Int, B>",
        "Rel<fibre(face), B>",
        "Rel<other(j), B>",
        "Rel<fibre(j), Bool>",
        "Rel<B, fibre(j)>",
    ] {
        let found = errors(&declaration(codomain));
        assert!(
            found
                .iter()
                .any(|e| e.contains("InvalidCubicalDeclaration") && e.contains("@builtin_glue")),
            "{codomain} {found:?}"
        );
    }
}

#[test]
fn glue_application_checks_the_shapes_of_preceding_value_arguments() {
    // The witness must have the right domain at every point. This type
    // check still cannot discharge the kernel obligation for an equivalence.
    let valid = "type I is @builtin_interval;
        type Rel<X, Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Other<X, Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<B>(face: I, fibre: pure fn(I) -> Type, evidence: fn(j: I) -> Rel<fibre(j), B>) is @builtin_glue;
        fn take(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Bool>, x: Join<Bool>(i, t, e)) -> Bool { @builtin_unglue(x) }";
    let found = errors(valid);
    assert!(found.is_empty(), "{found:?}");
    for (original, replacement) in [
        ("i: I", "i: Int"),
        ("t: pure fn(I) -> Type", "t: pure fn(Int) -> Type"),
        ("t: pure fn(I) -> Type", "t: pure fn(I) -> Int"),
        (", e: fn(k: I)", ", e: fn(k: Int)"),
        ("e: fn(k: I) -> Rel", "e: async fn(k: I) -> Rel"),
        ("t: pure fn(I) -> Type", "t: async fn(I) -> Type"),
        ("t: pure fn(I) -> Type", "t: fn(I) -> Type"),
        ("Join<Bool>(i, t, e)", "Join<Bool>"),
        ("Rel<t(k), Bool>", "Bool"),
        ("Rel<t(k), Bool>", "Other<t(k), Bool>"),
        ("Rel<t(k), Bool>", "Rel<Int, Bool>"),
        ("Rel<t(k), Bool>", "Rel<t(i), Bool>"),
        (
            "e: fn(k: I) -> Rel<t(k), Bool>",
            "u: pure fn(I) -> Type, e: fn(k: I) -> Rel<u(k), Bool>",
        ),
        ("i, t, e", "i, e, t"),
        ("i, t, e", "i, t, unknown_e"),
    ] {
        assert_eq!(valid.matches(original).count(), 1, "{original}");
        let found = errors(&valid.replace(original, replacement));
        assert!(
            found.iter().any(|e| e.contains("E405")),
            "{replacement} {found:?}"
        );
    }
    let found = errors(&valid.replace("Rel<t(k), Bool>", "Rel<t(k), Int>"));
    assert!(found.iter().any(|e| e.contains("Mismatch")), "{found:?}");
}

#[test]
fn cubical_elimination_preserves_the_declared_carrier() {
    let primitive = r#"
type I is @builtin_interval;
type Equiv<A, B> is { forward: fn(A) -> B, inverse: fn(B) -> A };
type Join<A>(phi: I, family: pure fn(I) -> Type, equiv: fn(i: I) -> Equiv<family(i), A>) is @builtin_glue;
"#;
    let source = |result: &str| {
        format!(
            "{primitive} fn take(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Equiv<t(k), Int>, x: Join<Int>(i, t, e)) -> {result} {{ @builtin_unglue(x) }}"
        )
    };
    let found = errors(&source("Int"));
    assert!(found.is_empty(), "{found:?}");
    let found = errors(&source("Bool"));
    assert!(
        found.iter().any(|err| err.contains("Mismatch")),
        "{found:?}"
    );
    let exchange = format!(
        "{primitive} fn bad(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Equiv<t(k), Int>, x: Join<Int>(i, t, e)) -> Join<Bool>(i, t, e) {{ x }}"
    );
    let found = errors(&exchange);
    assert!(
        found.iter().any(|err| err.contains("Mismatch")),
        "{found:?}"
    );
    for (indices, accepted) in [("i, t, e", true), ("j, t, e", false), ("i, u, h", false)] {
        let source = format!(
            "{primitive} fn keep(i: I, j: I, t: pure fn(I) -> Type, u: pure fn(I) -> Type,
             e: fn(k: I) -> Equiv<t(k), Int>, h: fn(k: I) -> Equiv<u(k), Int>,
             x: Join<Int>(i, t, e)) -> Join<Int>({indices}) {{ x }}"
        );
        let found = errors(&source);
        assert_eq!(found.is_empty(), accepted, "{indices} {found:?}");
    }
}

#[test]
fn contextual_builtins_report_operand_errors_at_any_position() {
    for body in [
        "@builtin_refl(missing)",
        "@builtin_ap(move |x: Int| x, missing)",
        "@builtin_ap(move |x: Int| missing, @builtin_refl(1))",
    ] {
        let found = errors(&format!("fn bad() -> Int {{ {body} }}"));
        assert!(
            found.iter().any(|error| error.contains("UnboundVariable") && error.contains("missing")),
            "{body}: {found:?}"
        );
    }
    let found = errors("fn bad(h: fn(Int) -> Int) -> Int { @builtin_refl(h(false)) }");
    assert!(found.iter().any(|error| error.contains("Mismatch")), "{found:?}");
}

#[test]
fn contextual_builtins_retain_only_borrows_that_can_escape_the_caller() {
    let valid = "fn retain(x: &Int) -> &Int { @builtin_path_app(@builtin_refl(x), @builtin_i0) }";
    let found = errors(valid);
    assert!(found.is_empty(), "{found:?}");
    for body in [
        "@builtin_path_app(@builtin_refl(&local), @builtin_i0)",
        "let p = @builtin_refl(&local); @builtin_path_app(p, @builtin_i1)",
        "let held = &local; @builtin_path_app(@builtin_ap(move |x: Int| held, @builtin_refl(1)), @builtin_i0)",
    ] {
        let found = errors(&format!("fn bad() -> &Int {{ let local = 7; {body} }}"));
        assert!(
            found.iter().any(|error| error.contains("DanglingReference") && error.contains("local")),
            "{body}: {found:?}"
        );
    }
}

#[test]
fn type_markers_cannot_inhabit_a_contextual_value_type() {
    for marker in ["@builtin_interval", "@builtin_path", "@builtin_glue"] {
        for suffix in ["", "()", "(42)"] {
            let source = format!("fn fabricate() -> Int {{ {marker}{suffix} }}");
            let found = errors(&source);
            assert!(
                found.iter().any(|e| e.contains("E0444")
                    && e.contains(marker)
                    && e.contains("type marker")),
                "{source}: {found:?}"
            );
        }
    }
    // Ordinary functions and other operations in the same namespace remain
    // usable. The marker check must not be a spelling-prefix test.
    let found = errors(
        r#"
        type I is @builtin_interval;
        type Line<A>(a: A, b: A) is @builtin_path;
        fn builtin_glue(x: Int) -> Int { x }
        fn run(x: Int) -> Int {
            builtin_glue(@builtin_path_app(@builtin_refl(x), @builtin_interval_rev(@builtin_i1)))
        }
        "#,
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn a_glue_annotation_never_supplies_a_missing_introduction() {
    // Typing an elimination of a caller-supplied value is distinct from
    // proving an introduction. Keep both the indices and carrier identical.
    let valid = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<A>(p: I, t: pure fn(I) -> Type, e: fn(j: I) -> Rel<t(j), A>) is @builtin_glue;
        fn take(i: I, f: pure fn(I) -> Type, eqv: fn(k: I) -> Rel<f(k), Int>,
                x: Join<Int>(i, f, eqv)) -> Int {
            let value: Join<Int>(i, f, eqv) = x;
            @builtin_unglue(value)
        }
    "#;
    let found = errors(valid);
    assert!(found.is_empty(), "{found:?}");
    for input in ["@builtin_glue(i, f, eqv)", "@builtin_glue(x)"] {
        let source = valid.replace("= x;", &format!("= {input};"));
        let found = errors(&source);
        assert!(
            found.iter().any(|e| e.contains("E0444")
                && e.contains("@builtin_glue")
                && e.contains("type marker")),
            "{input}: {found:?}"
        );
    }
}
