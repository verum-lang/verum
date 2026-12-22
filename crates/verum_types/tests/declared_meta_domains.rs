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
fn empty_glue_introduction_synthesizes_its_owner_carrier_and_indices() {
    let program = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>) is @builtin_glue;
        fn make<A>(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),A>,x:A)
            -> Join<A>(@builtin_i0,t,e) { @builtin_glue_empty(@builtin_i0,t,e,x) }
        fn read(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>,x:Int) -> Int {
            let value = @builtin_glue_empty(@builtin_i0(),t,e,x);
            @builtin_unglue(value)
        }
    "#;
    let found = errors(program);
    assert!(found.is_empty(), "{found:?}");
    let wrong = errors(&program.replace("x:Int) -> Int", "x:Int) -> Bool"));
    assert!(wrong.iter().any(|e| e.contains("Mismatch")), "{wrong:?}");
}

const CLOSED_GLUE: &str = r#"
type I is @builtin_interval;
type Rel<A,B> is { forward: fn(A)->B, inverse: fn(B)->A };
type Join<A>(p:I,t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),A>) is @builtin_glue;
fn pack(t:pure fn(I)->Type, e:fn(j:I)->Rel<t(j),Int>, x:Int)
    -> Join<Int>(@builtin_i0,t,e) { @builtin_glue_empty(@builtin_i0,t,e,x) }
fn read(t:pure fn(I)->Type, e:fn(j:I)->Rel<t(j),Int>, g:Join<Int>(@builtin_i0,t,e))
    -> Int { @builtin_unglue(g) }
fn identity() -> Rel<Int,Int> {
    Rel { forward: |x:Int| x, inverse: |x:Int| x }
}
fn closed() -> Int {
    let family: pure fn(I)->Type = |point:I| -> Type { Int };
    let evidence: fn(i:I)->Rel<family(i),Int> = |j:I| { identity() };
    let g = pack(family,evidence,73);
    read(family,evidence,g)
}
"#;

#[test]
fn constant_family_reduces_for_evidence_without_losing_its_identity() {
    let found = errors(CLOSED_GLUE);
    assert!(found.is_empty(), "{found:?}");
    for invalid in [
        CLOSED_GLUE.replace("{ Int };", "{ Bool };"),
        CLOSED_GLUE.replace("{ Int };", "{ 42 };"),
        CLOSED_GLUE.replace("{ Int };", "{ Type };"),
        CLOSED_GLUE.replace("{ Int };", "{ let Int = 7; Int };"),
        CLOSED_GLUE.replace("pure fn(I)->Type =", "fn(I)->Type ="),
        CLOSED_GLUE.replace("family(i)", "family(true)"),
        CLOSED_GLUE.replace("let family:", "let mut family:"),
        CLOSED_GLUE.replace("let g =", "let other: pure fn(I)->Type = |j:I| { Int }; let g =")
            .replace("read(family,evidence,g)", "read(other,evidence,g)"),
        CLOSED_GLUE.replace("@builtin_i0", "@builtin_i1"),
    ] {
        assert!(!errors(&invalid).is_empty(), "accepted {invalid}");
    }
}

#[test]
fn empty_glue_requires_a_primitive_empty_face_and_the_exact_family_and_base() {
    let program = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Other<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>) is @builtin_glue;
        fn make(i:I,i0:I,t:pure fn(I)->Type,u:pure fn(I)->Type,
                e:fn(j:I)->Rel<t(j),Int>,f:fn(j:I)->Rel<t(j),Int>,
                h:fn(j:I)->Other<t(j),Int>,x:Int) -> Join<Int>(@builtin_i0,t,e) {
            @builtin_glue_empty(@builtin_i0,t,e,x)
        }
    "#;
    let found = errors(program);
    assert!(found.is_empty(), "{found:?}");
    let call = "@builtin_glue_empty(@builtin_i0,t,e,x)";
    for replacement in [
        "@builtin_glue_empty",
        "@builtin_glue_empty(@builtin_i0,t,e)",
        "@builtin_glue_empty(@builtin_i0,t,e,x,x)",
        "@builtin_glue_empty(@builtin_i0(x),t,e,x)",
        "@builtin_glue_empty(@builtin_i1,t,e,x)",
        "@builtin_glue_empty(i,t,e,x)",
        "@builtin_glue_empty(i0,t,e,x)",
        "@builtin_glue_empty(@builtin_interval_rev(@builtin_i1),t,e,x)",
        "@builtin_glue_empty(@builtin_i0,u,e,x)",
        "@builtin_glue_empty(@builtin_i0,t,f,x)",
        "@builtin_glue_empty(@builtin_i0,t,h,x)",
        "@builtin_glue_empty(@builtin_i0,t,e,true)",
        "@builtin_glue_empty(@builtin_i0,t,e,@builtin_join(x))",
        "@builtin_glue_empty(@builtin_i0,t,e,unknown_base)",
    ] {
        let found = errors(&program.replace(call, replacement));
        assert!(!found.is_empty(), "{replacement}");
    }
    for index in ["@builtin_i1", "i", "i0"] {
        let found = errors(&program.replace("Join<Int>(@builtin_i0", &format!("Join<Int>({index}")));
        assert!(found.iter().any(|e| e.contains("Mismatch")), "{index}: {found:?}");
    }
    let namesake = program.replace("fn make(i:I,i0:I,", "let i0:I = @builtin_i1; fn make(i:I,");
    let found = errors(&namesake);
    assert!(found.is_empty(), "{found:?}");
    let forged = namesake.replace(call, "@builtin_glue_empty(i0,t,e,x)");
    let found = errors(&forged);
    assert!(found.iter().any(|e| e.contains("E405") && e.contains("@builtin_i0")), "{found:?}");
}

#[test]
fn persistent_glue_does_not_duplicate_exclusive_access() {
    let program = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        fn project(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),&mut Int>,x:&mut Int)->&mut Int {
            @builtin_unglue(@builtin_glue_empty(@builtin_i0,t,e,x))
        }
    "#;
    let found = errors(program);
    assert!(found.iter().any(|e| e.contains("E405") && e.contains("exclusive")), "{found:?}");
    let shared = errors(&program.replace("&mut Int", "&Int"));
    assert!(shared.is_empty(), "{shared:?}");
}

#[test]
fn empty_glue_projection_preserves_the_base_loan() {
    let declarations = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
    "#;
    for body in [
        "@builtin_unglue(@builtin_glue_empty(@builtin_i0,t,e,BASE))",
        "let g = @builtin_glue_empty(@builtin_i0,t,e,BASE); @builtin_unglue(g)",
    ] {
        let program = |origin: &str| format!(
            "{declarations}
             fn project(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),&Int>,x:&Int) -> &Int {{
                 let local = 7;
                 {}
             }}", body.replace("BASE", origin)
        );
        let found = errors(&program("x"));
        assert!(found.is_empty(), "{body}: {found:?}");
        let found = errors(&program("&local"));
        assert!(
            found.iter().any(|e| e.contains("DanglingReference") && e.contains("local")),
            "{body}: {found:?}"
        );
    }
}

#[test]
fn empty_glue_cannot_obtain_a_family_or_carrier_from_the_elimination_context() {
    let program = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        fn read(t:pure fn(I)->Type,e:fn(j:I)->Rel<t(j),Int>) -> Int {
            @builtin_unglue(@builtin_glue_empty(@builtin_i0,t,e,37))
        }
    "#;
    let found = errors(program);
    assert!(found.is_empty(), "{found:?}");
    for relation in ["Rel<Int,Int>", "Rel<t(j),t(j)>", "Rel<t(j),Bool>", "Int"] {
        let found = errors(&program.replace("Rel<t(j),Int>", relation));
        assert!(found.iter().any(|e| e.contains("E405") || e.contains("Mismatch")), "{relation}: {found:?}");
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
    for valid in [
        "fn retain(x: &Int) -> &Int { @builtin_path_app(@builtin_refl(x), @builtin_i0) }",
        "fn retain(x: &Int) -> &Int { let p = @builtin_refl(x); @builtin_path_app(@builtin_sym(p), @builtin_i1) }",
        "fn copy() -> Int { let local = 7; let p = @builtin_refl(&local); *@builtin_path_app(p, @builtin_i0) }",
        "fn retain<A>(x: A) -> A { @builtin_path_app(@builtin_refl(x), @builtin_i1) }",
    ] {
        let found = errors(valid);
        assert!(found.is_empty(), "{valid}: {found:?}");
    }
    let generic = errors(
        "fn bad<T>(f: fn(&Int) -> T) -> T {
            let local = 7;
            @builtin_path_app(@builtin_refl(f(&local)), @builtin_i0)
        }",
    );
    assert!(
        generic.iter().any(|e| e.contains("DanglingReference") && e.contains("local")),
        "{generic:?}"
    );
    for body in [
        "@builtin_path_app(@builtin_refl(&local), @builtin_i0)",
        "let p = @builtin_refl(&local); @builtin_path_app(p, @builtin_i1)",
        "let p = @builtin_refl(&local); @builtin_path_app(@builtin_sym(p), @builtin_i1)",
        "let p = @builtin_refl((&local, 4)); let pair = @builtin_path_app(p, @builtin_i0); pair.0",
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

// Reflexivity now synthesizes a precise Eq. Rejecting an unsound use of
// that witness is distinct from discharging a contextual builtin's result.
fn assert_witness_rejected(source: &str, synthesized: Option<&str>) {
    let found = errors(source);
    let rejected = if let Some(ty) = synthesized {
        found.iter().any(|e| e.contains(ty) && (e.starts_with("Mismatch {")
            || (e.contains("E400") && e.contains("Type mismatch in field 'item'"))))
    } else {
        found.iter().any(|e| e.contains("InvalidCubicalDeclaration")
            && e.contains("checked Glue witness"))
    };
    assert!(rejected, "{source}: {found:?}");
}

#[test]
fn a_contextual_builtin_cannot_introduce_glue_by_type_inference() {
    let declarations = r#"
        type I is @builtin_interval;
        type Rel<X,Y> is {forward:fn(X)->Y, inverse:fn(Y)->X};
        type Join<B>(face:I,fibre:pure fn(I)->Type,evidence:fn(j:I)->Rel<fibre(j),B>) is @builtin_glue;
        type Ribbon<B>(start:B,end:B) is @builtin_path;
        type Lift<T> is T;
        fn peel<A>(p:I,f:pure fn(I)->Type,r:fn(j:I)->Rel<f(j),A>,v:Join<A>(p,f,r))->A {
            @builtin_unglue(v)
        }
        fn relay<T>(value:T)->T { value }
    "#;
    let program = |body: &str, result: &str| {
        format!(
        "{declarations}
        fn choose(i:I,t:pure fn(I)->Type,e:fn(k:I)->Rel<t(k),Int>,x:Join<Int>(i,t,e)) -> {result} {{ {body} }}"
    )
    };
    for (body, result) in [
        ("INPUT", "Join<Int>(i,t,e)"),
        ("let v:Join<Int>(i,t,e)=INPUT; @builtin_unglue(v)", "Int"),
        ("let v=INPUT; peel(i,t,e,v)", "Int"),
        (
            "const item:Join<Int>(i,t,e)=INPUT; @builtin_unglue(item)",
            "Int",
        ),
        (
            "type Local is Join<Int>(i,t,e); let v:Local=INPUT; @builtin_unglue(v)",
            "Int",
        ),
        (
            "type Envelope is {item:Join<Int>(i,t,e)}; let v=Envelope{item:INPUT}; @builtin_unglue(v.item)",
            "Int",
        ),
        (
            "type Local is Join<Int>(i,t,e); let v:Local=INPUT; peel(i,t,e,v)",
            "Int",
        ),
        (
            "let v:Lift<Join<Int>(i,t,e)> = INPUT; @builtin_unglue(v)",
            "Int",
        ),
        ("let indirect=peel; indirect(i,t,e,INPUT)", "Int"),
        (
            "let indirect=relay; let v:Join<Int>(i,t,e)=indirect(INPUT); @builtin_unglue(v)",
            "Int",
        ),
        ("let v=relay(INPUT); v", "Join<Int>(i,t,e)"),
    ] {
        let valid = program(&body.replace("INPUT", "x"), result);
        let found = errors(&valid);
        assert!(found.is_empty(), "{valid}: {found:?}");
        for (argument, synthesized) in [
            ("@builtin_refl(12)", Some("Eq<Int,")),
            ("@builtin_join(12)", None),
        ] {
            let invalid = program(&body.replace("INPUT", argument), result);
            assert_witness_rejected(&invalid, synthesized);
        }
    }
    for (body, result) in [
        ("@builtin_refl(x)", "Ribbon<Join<Int>(i,t,e)>(x,x)"),
        ("panic(\"stop\")", "Join<Int>(i,t,e)"),
        ("let v=relay(x); @builtin_unglue(v)", "Int"),
    ] {
        let source = program(body, result);
        let found = errors(&source);
        assert!(found.is_empty(), "{source}: {found:?}");
    }
}

#[test]
fn a_contextual_builtin_cannot_supply_glue_inside_a_result() {
    for (ty, valid, read) in [
        ("Packet<G>", "Packet {field:x}", "@builtin_unglue(v.field)"),
        (
            "Maybe<G>",
            "Some(x)",
            "match v { Some(w)=>@builtin_unglue(w), None=>1 }",
        ),
        (
            "Cell<G>",
            "Cell {unit:1,item:Some(x)}",
            "match v.item { Some(w)=>@builtin_unglue(w), None=>1 }",
        ),
        ("(G,Int)", "(x,1)", "@builtin_unglue(v.0)"),
        ("&G", "&x", "@builtin_unglue(*v)"),
        ("[G; 1]", "[x]", "@builtin_unglue(v[0])"),
        ("Envelope", "Envelope {item:x}", "@builtin_unglue(v.item)"),
    ] {
        let ty = ty.replace('G', "Join<Int>(i,t,e)");
        for (term, synthesized) in [
            (valid, None),
            ("@builtin_refl(12)", Some("Eq<Int,")),
            ("relay(@builtin_join(12))", None),
        ] {
            let source = format!(
                r#"
                type I is @builtin_interval;
                type Rel<X,Y> is {{forward:fn(X)->Y, inverse:fn(Y)->X}};
                type Join<B>(face:I,fibre:pure fn(I)->Type,evidence:fn(j:I)->Rel<fibre(j),B>) is @builtin_glue;
                type Packet<T> is {{field:T}};
                type Maybe<T> is None | Some(T);
                type Cell<T> is {{unit:Int,item:Maybe<T>}};
                fn relay<T>(x:T)->T {{x}}
                fn choose(i:I,t:pure fn(I)->Type,e:fn(k:I)->Rel<t(k),Int>,x:Join<Int>(i,t,e)) -> Int {{
                    type Envelope is {{item:Join<Int>(i,t,e)}};
                    let v: {ty} = {term};
                    {read}
                }}"#
            );
            if term == valid {
                let found = errors(&source);
                assert!(found.is_empty(), "{source}: {found:?}");
            } else {
                assert_witness_rejected(&source, synthesized);
            }
        }
    }
}

fn checker_with_glue_parameter() -> (TypeChecker, verum_types::Type) {
    use verum_types::Type;

    let module = Parser::new(r#"
        type I is @builtin_interval;
        type Rel<X,Y> is {forward:fn(X)->Y, inverse:fn(Y)->X};
        type Join<B>(face:I,fibre:pure fn(I)->Type,evidence:fn(j:I)->Rel<fibre(j),B>) is @builtin_glue;
        fn keep(i:I,t:pure fn(I)->Type,e:fn(k:I)->Rel<t(k),Int>,x:Join<Int>(i,t,e)) -> Join<Int>(i,t,e) {x}
    "#).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    assert!(checker.prepare_module_declarations(&module).is_empty());
    for item in &module.items {
        checker.check_item(item).unwrap();
    }
    let Type::Function { params, .. } = checker.ctx_env_lookup("keep").unwrap().ty.clone() else {
        panic!("registered function");
    };
    let glue = params.last().unwrap().clone();
    (checker, glue)
}

#[test]
fn a_contextual_builtin_remains_constrained_across_standalone_statements() {
    use verum_ast::{Ident, Pattern, Stmt, StmtKind};
    use verum_types::TypeError;

    let (mut checker, glue) = checker_with_glue_parameter();
    let producer = Parser::new("@builtin_join(12)").parse_expr().unwrap();
    let span = producer.span;
    let statement = Stmt::new(
        StmtKind::Let {
            pattern: Pattern::ident(Ident::new("pending", span), false, span),
            ty: None,
            value: Some(producer),
        },
        span,
    );
    checker.check_stmt(&statement).unwrap();
    let use_site = Parser::new("pending").parse_expr().unwrap();
    assert!(matches!(
        checker.check(&use_site, glue),
        Err(TypeError::InvalidCubicalDeclaration { span: site, message })
            if site == span && message.contains("checked Glue witness")
    ));
}

#[test]
fn a_contextual_builtin_result_has_a_bounded_traversal() {
    use verum_types::{Type, TypeError};

    // The visitor's work list handles tuple fields from the end. A small
    // aggregate reaches its witness and an excessive one must fail closed.
    for (width, expected) in [(32, "checked Glue witness"), (4097, "type traversal limit")] {
        let (mut checker, glue) = checker_with_glue_parameter();
        let produce = Parser::new("@builtin_join(12)").parse_expr().unwrap();
        let mut fields = List::from_single(glue);
        fields.extend((0..width).map(|_| Type::int()));
        assert!(matches!(
            checker.check(&produce, Type::Tuple(fields)),
            Err(TypeError::InvalidCubicalDeclaration { span, message })
                if span == produce.span && message.contains(expected)
        ));
    }
}

#[test]
fn universe_path_endpoints_check_the_carrier_and_indices_of_an_indexed_type() {
    let source = r#"
        type I is @builtin_interval;
        type HottPath<A>(a:A,b:A) is @builtin_path;
        type Rel<X,Y> is {forward:fn(X)->Y, inverse:fn(Y)->X};
        type Join<B>(face:I,fibre:pure fn(I)->Type,evidence:fn(j:I)->Rel<fibre(j),B>) is @builtin_glue;
        fn keep<A,B>(p:HottPath<Type>(A,B))->HottPath<Type>(A,B) {p}
        fn read(i:I,j:I,t:pure fn(I)->Type,e:fn(k:I)->Rel<t(k),Int>,
                p:HottPath<Type>(Int,Join<Int>(i,t,e))) -> HottPath<Type>(Int,Join<Int>(i,t,e)) {
            keep<Int,Join<Int>(i,t,e)>(p)
        }
    "#;
    let found = errors(source);
    assert!(found.is_empty(), "{found:?}");
    for endpoint in ["Join<Int>(j,t,e)", "Join<Bool>(i,t,e)"] {
        let invalid = source.replace("p:HottPath<Type>(Int,Join<Int>(i,t,e))",
            &format!("p:HottPath<Type>(Int,{endpoint})"));
        let found = errors(&invalid);
        assert!(found.iter().any(|e| e.starts_with("Mismatch {")), "{endpoint}: {found:?}");
    }
}

#[test]
fn a_contextual_builtin_cannot_escape_through_a_generic_result_or_transport() {
    let declarations = r#"
        type I is @builtin_interval;
        type HottPath<A>(a: A, b: A) is @builtin_path;
        type Void is !;
        type Rel<X, Y> is { forward: fn(X) -> Y, inverse: fn(Y) -> X };
        type Join<B>(face: I, fibre: pure fn(I) -> Type, evidence: fn(j: I) -> Rel<fibre(j), B>) is @builtin_glue;
        type Packet<T> is { field: T };
        type Maybe<T> is None | Some(T);
    "#;

    // 1. Direct generic forges must be rejected at declaration (including via
    //    nested containers, callables, references, and renamed aliases).
    for bad in [
        "fn forge<T>() -> T { INPUT }",
        "fn forge<T>() -> Maybe<T> { INPUT }",
        "fn forge<T>() -> Packet<T> { INPUT }",
        "fn forge<T>() -> (Int, T) { INPUT }",
        "fn forge<T>() -> &T { INPUT }",
        "fn forge<T>() -> fn() -> T { INPUT }",
        "fn forge<T>() -> T { let local = INPUT; local }",
        r#"
            fn forge<T>() -> T { INPUT }
            fn use_1(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>) -> Join<Int>(i, t, e) {
                let alias = forge;
                alias<Join<Int>(i, t, e)>()
            }
        "#,
    ] {
        let source = format!("{declarations}\n{bad}");
        assert_witness_rejected(&source.replace("INPUT", "@builtin_join(12)"), None);
        assert_witness_rejected(&source.replace("INPUT", "@builtin_refl(12)"), Some("Eq<Int,"));
    }
    let projected = "fn forge<T>(x: Int) -> T { @builtin_path_app(@builtin_refl(x), @builtin_i0) }";
    assert_witness_rejected(&format!("{declarations}\n{projected}"), Some("Int"));

    // 2. Bad operand shapes on @builtin_hcomp / @builtin_path_app / @builtin_transport.
    for bad in [
        "fn bad<T>() -> T { @builtin_hcomp(@builtin_i0, |i: I| 1, 2) }",
        "fn bad<T>(x: Int) -> T { @builtin_path_app(x, @builtin_i0) }",
        "fn bad<T>(x: Int) -> T { @builtin_transport(12, x) }",
    ] {
        let source = format!("{declarations}\n{bad}");
        let found = errors(&source);
        assert!(!found.is_empty(), "accepted {bad}");
    }

    // 3. @builtin_transport declarations compile for ordinary types, yet still
    //    reject Glue instantiations across direct calls, local renames,
    //    transitive wrappers, and forward declarations.
    let transport_ok = format!(
        r#"{declarations}
        fn tr<A, B>(p: HottPath<Type>(A, B), x: A) -> B {{ @builtin_transport(p, x) }}
        fn ok(p: HottPath<Type>(Int, Bool)) -> Bool {{ tr<Int, Bool>(p, 42) }}
        "#
    );
    assert!(errors(&transport_ok).is_empty(), "{:?}", errors(&transport_ok));

    for bad_transport in [
        r#"
            fn tr<A, B>(p: HottPath<Type>(A, B), x: A) -> B { @builtin_transport(p, x) }
            fn use_1(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>, p: HottPath<Type>(Int, Join<Int>(i, t, e))) -> Join<Int>(i, t, e) {
                tr<Int, Join<Int>(i, t, e)>(p, 42)
            }
        "#,
        r#"
            fn tr<A, B>(p: HottPath<Type>(A, B), x: A) -> B { @builtin_transport(p, x) }
            fn use_1(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>, p: HottPath<Type>(Int, Join<Int>(i, t, e))) -> Join<Int>(i, t, e) {
                let renamed = tr;
                renamed<Int, Join<Int>(i, t, e)>(p, 42)
            }
        "#,
        r#"
            fn tr<A, B>(p: HottPath<Type>(A, B), x: A) -> B { @builtin_transport(p, x) }
            fn wrap<U>(p: HottPath<Type>(Int, U), x: Int) -> U { tr(p, x) }
            fn use_1(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>, p: HottPath<Type>(Int, Join<Int>(i, t, e))) -> Join<Int>(i, t, e) {
                wrap<Join<Int>(i, t, e)>(p, 42)
            }
        "#,
        r#"
            fn use_1(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>, p: HottPath<Type>(Int, Join<Int>(i, t, e))) -> Join<Int>(i, t, e) {
                forward_tr<Int, Join<Int>(i, t, e)>(p, 42)
            }
            fn forward_tr<A, B>(p: HottPath<Type>(A, B), x: A) -> B { @builtin_transport(p, x) }
        "#,
    ] {
        let source = format!("{declarations}\n{bad_transport}");
        let found = errors(&source);
        assert!(
            found.iter().any(|e| e.contains("InvalidCubicalDeclaration")
                && e.contains("checked Glue witness")),
            "{bad_transport}: {found:?}"
        );
    }

    // 4. Positive controls: parametric identity, lawful uninhabited elimination
    //    (including forward-declared diverging functions), optional empty sums,
    //    checked path-forming operations, and checked hcomp / path_app transfers.
    let valid = format!(
        r#"{declarations}
        fn id<T>(x: T) -> T {{ x }}
        fn absurd<A>(v: Void) -> A {{ v }}
        fn none_box<T>() -> Maybe<T> {{ Maybe.None }}
        fn refl<A>(x: A) -> HottPath<A>(x, x) {{ @builtin_refl(x) }}
        fn sym<A>(a: A, b: A, p: HottPath<A>(a, b)) -> HottPath<A>(b, a) {{ @builtin_sym(p) }}
        fn hcomp<A>(phi: I, walls: fn(I) -> A, base: A) -> A {{ @builtin_hcomp(phi, walls, base) }}
        fn connection_and<A>(a: A, b: A, p: Path<A>(a, b), i: I, j: I) -> A {{
            @builtin_path_app(p, @builtin_interval_meet(i, j))
        }}
        fn check_all(
            i: I,
            t: pure fn(I) -> Type,
            e: fn(k: I) -> Rel<t(k), Int>,
            x: Join<Int>(i, t, e),
            walls: fn(I) -> Join<Int>(i, t, e),
            v: Void,
            p: Path<Join<Int>(i, t, e)>(x, x),
        ) -> Int {{
            let a = id(x);
            let b: Join<Int>(i, t, e) = absurd(v);
            let c: Join<Int>(i, t, e) = forward_stop();
            let d: Maybe<Join<Int>(i, t, e)> = none_box();
            let r: HottPath<Join<Int>(i, t, e)>(x, x) = refl(x);
            let s: HottPath<Join<Int>(i, t, e)>(x, x) = sym(x, x, r);
            let h = hcomp(i, walls, a);
            let k = @builtin_path_app(p, @builtin_interval_meet(i, i));
            let _ = (b, c, d, s);
            @builtin_unglue(h) + @builtin_unglue(k)
        }}
        fn forward_stop<T>() -> T {{ panic("unreachable") }}
        "#
    );
    let found = errors(&valid);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn an_archived_generic_function_without_parameter_transfer_cannot_forged_glue() {
    use std::sync::Arc;
    use verum_types::core_metadata::{
        CoreMetadata, FunctionDescriptor, GenericParam as MetaGenericParam,
        ParamDescriptor as MetaParamDescriptor,
    };

    let mut metadata = CoreMetadata::default();
    let add_fn = |meta: &mut CoreMetadata,
                  name: &str,
                  generics: &[&str],
                  params: &[(&str, &str)],
                  ret: &str| {
        let full = Text::from(format!("cubical_archive.{name}"));
        meta.functions.insert(
            full,
            FunctionDescriptor {
                name: Text::from(name),
                module_path: Text::from("cubical_archive"),
                origin_module_path: verum_common::Maybe::None,
                source_signature: verum_common::Maybe::None,
                generic_params: generics
                    .iter()
                    .enumerate()
                    .map(|(idx, g)| MetaGenericParam {
                        name: Text::from(*g),
                        bounds: List::new(),
                        type_bounds: List::new(),
                        default: verum_common::Maybe::None,
                        pid: verum_common::Maybe::Some(idx as u16),
                    })
                    .collect(),
                params: params
                    .iter()
                    .map(|(n, ty)| MetaParamDescriptor {
                        name: Text::from(*n),
                        ty: Text::from(*ty),
                        declared_ty: Text::from(*ty),
                        has_default: false,
                        default_literal: verum_common::Maybe::None,
                    })
                    .collect(),
                return_type: Text::from(ret),
                contexts: List::new(),
                is_async: false,
                is_unsafe: false,
                intrinsic_id: verum_common::Maybe::None,
                parent_type: verum_common::Maybe::None,
                impl_generic_names: List::new(),
                is_const: false,
                is_public: true,
                decl_span: verum_common::Maybe::None,
                explicit_type_param_ids: verum_common::Maybe::None,
            },
        );
    };
    add_fn(&mut metadata, "archived_forge", &["T"], &[], "__generic_0");
    add_fn(
        &mut metadata,
        "archived_id",
        &["T"],
        &[("x", "__generic_0")],
        "__generic_0",
    );
    add_fn(
        &mut metadata,
        "archived_absurd",
        &["A"],
        &[("v", "Never")],
        "__generic_0",
    );

    let run = |body: &str| -> List<Text> {
        let source = format!(
            r#"
            mount cubical_archive.archived_forge;
            mount cubical_archive.archived_forge as renamed_forge;
            mount cubical_archive.archived_id;
            mount cubical_archive.archived_absurd;
            type I is @builtin_interval;
            type Void is !;
            type Rel<X, Y> is {{ forward: fn(X) -> Y, inverse: fn(Y) -> X }};
            type Join<B>(face: I, fibre: pure fn(I) -> Type, evidence: fn(j: I) -> Rel<fibre(j), B>) is @builtin_glue;
            {body}
            "#
        );
        let mut registry = verum_modules::ModuleRegistry::new();
        let id = verum_modules::ModuleId::new(1);
        let path = verum_modules::ModulePath::from_str("cubical_archive");
        let empty = Parser::new("").parse_module().unwrap();
        let mut info = verum_modules::ModuleInfo::new(
            id,
            path,
            empty,
            verum_ast::FileId::new(1),
            "".into(),
        );
        info.exports = verum_modules::extract_exports_from_module(&info.ast, id, &info.path).unwrap();
        registry.register(info);
        let ast = Parser::new(&source).parse_module().expect("source grammar");
        let mut checker = TypeChecker::new_with_core(Arc::new(metadata.clone()));
        checker.register_primitives();
        checker.set_current_module_path("consumer");
        checker.set_module_registry_direct(registry);
        checker.register_stdlib_types_for_module(&ast);
        let mut errs: List<Text> = checker
            .prepare_module_declarations(&ast)
            .into_iter()
            .map(|e| format!("{e:?}").into())
            .collect();
        for item in &ast.items {
            if let Err(e) = checker.check_item(item) {
                errs.push(format!("{e:?}").into());
            }
        }
        errs.extend(checker.take_deferred_errors().into_iter().map(|e| format!("{e:?}").into()));
        errs.extend(checker.diagnostic_sources().iter().map(|e| format!("{e:?}").into()));
        errs
    };

    // Archived forge (direct, mount-renamed, and local-renamed) must reject Glue.
    for bad in [
        r#"fn bad(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>) -> Join<Int>(i, t, e) {
            archived_forge<Join<Int>(i, t, e)>()
        }"#,
        r#"fn bad(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>) -> Join<Int>(i, t, e) {
            renamed_forge<Join<Int>(i, t, e)>()
        }"#,
        r#"fn bad(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>) -> Join<Int>(i, t, e) {
            let local_alias = archived_forge;
            local_alias<Join<Int>(i, t, e)>()
        }"#,
    ] {
        let found = run(bad);
        assert!(
            found.iter().any(|e| e.contains("InvalidCubicalDeclaration")
                && e.contains("checked Glue witness")),
            "{bad}: {found:?}"
        );
    }

    // Archived identity and uninhabited elimination remain accepted.
    let good = r#"
        fn good(i: I, t: pure fn(I) -> Type, e: fn(k: I) -> Rel<t(k), Int>, x: Join<Int>(i, t, e), v: Void) -> Int {
            let a = archived_id(x);
            let b: Join<Int>(i, t, e) = archived_absurd(v);
            let _ = b;
            @builtin_unglue(a)
        }
    "#;
    let found = run(good);
    assert!(found.is_empty(), "{found:?}");
}
