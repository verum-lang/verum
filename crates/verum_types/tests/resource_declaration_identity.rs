//! T1558: resource constraints belong to resolved declarations, not leaf names.
use verum_ast::{ItemKind, Module};
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;

fn parse(source: &str) -> Module {
    Parser::new(source).parse_module().expect("valid source")
}
fn declarations(checker: &mut TypeChecker, module: &Module, owner: &str) {
    checker.set_current_module_path(owner);
    for item in &module.items {
        if let ItemKind::Type(decl) = &item.kind {
            checker
                .register_type_declaration(decl)
                .expect("source declaration");
        }
    }
}
fn errors(reverse: bool, source: &str) -> Vec<String> {
    errors_with_declarations(
        reverse,
        "public type affine Token is { id: Int };",
        "public type Token is { pad: Int, id: Int };",
        source,
    )
}
fn errors_with_declarations(reverse: bool, alpha: &str, beta: &str, source: &str) -> Vec<String> {
    let mut checker = TypeChecker::new();
    let alpha = parse(alpha);
    let beta = parse(beta);
    if reverse {
        declarations(&mut checker, &beta, "beta");
        declarations(&mut checker, &alpha, "alpha");
    } else {
        declarations(&mut checker, &alpha, "alpha");
        declarations(&mut checker, &beta, "beta");
    }
    let module = parse(source);
    declarations(&mut checker, &module, "consumer");
    let mut errors = Vec::new();
    for item in &module.items {
        if let ItemKind::Function(decl) = &item.kind {
            if let Err(e) = checker.register_function_signature(decl) {
                errors.push(format!("{e:?}"));
            }
        }
    }
    for item in &module.items {
        if let ItemKind::Function(_) = &item.kind {
            if let Err(e) = checker.check_item(item) {
                errors.push(format!("{e:?}"));
            }
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| format!("{e:?}")),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| format!("{e:?}")),
    );
    errors
}
fn accepted(source: &str) {
    for reverse in [false, true] {
        let errors = errors(reverse, source);
        assert!(errors.is_empty(), "reverse={reverse}: {errors:?}");
    }
}
fn moved(source: &str) {
    for reverse in [false, true] {
        let errors = errors(reverse, source);
        assert!(
            errors.iter().any(|e| e.contains("MovedValueUsed")),
            "reverse={reverse}: {errors:?}"
        );
    }
}

#[test]
fn unrelated_qualified_ordinary_type_remains_reusable_in_both_orders() {
    accepted("fn consume(x: beta.Token) {} fn probe(x: beta.Token) { consume(x); consume(x); }");
}
#[test]
fn qualified_affine_type_still_rejects_second_consumption_in_both_orders() {
    moved("fn consume(x: alpha.Token) {} fn probe(x: alpha.Token) { consume(x); consume(x); }");
}
#[test]
fn qualified_affine_borrows_do_not_consume_in_both_orders() {
    accepted(
        "fn observe(x: &alpha.Token) {} fn consume(x: alpha.Token) {} fn probe(x: alpha.Token) { observe(&x); observe(&x); consume(x); }",
    );
}
#[test]
fn ordinary_local_declaration_shadows_foreign_resource() {
    accepted(
        "type Token is { id: Int }; fn consume(x: Token) {} fn probe(x: Token) { consume(x); consume(x); }",
    );
}
#[test]
fn alias_of_qualified_ordinary_type_remains_reusable() {
    accepted(
        "type Alias is beta.Token; fn consume(x: Alias) {} fn probe(x: Alias) { consume(x); consume(x); }",
    );
}
#[test]
fn alias_of_qualified_affine_type_keeps_consumption_constraint() {
    moved(
        "type Alias is alpha.Token; fn consume(x: Alias) {} fn probe(x: Alias) { consume(x); consume(x); }",
    );
}
#[test]
fn unknown_owner_cannot_borrow_a_foreign_resource_constraint() {
    for reverse in [false, true] {
        let errors = errors(
            reverse,
            "fn consume(x: missing.Token) {} fn probe(x: missing.Token) { consume(x); consume(x); }",
        );
        assert!(
            !errors.iter().any(|e| e.contains("MovedValueUsed")),
            "unknown owner borrowed affine alpha.Token: {errors:?}"
        );
    }
}

#[test]
fn generic_alias_preserves_affine_owner_and_substitution() {
    for reverse in [false, true] {
        let errors = errors_with_declarations(
            reverse,
            "public type affine Token<T> is { value: T };",
            "public type Token<T> is { pad: Int, value: T };",
            "type Alias<T> is alpha.Token<T>; fn consume(x: Alias<Int>) {} fn probe(x: Alias<Int>) { consume(x); consume(x); }",
        );
        assert!(
            errors.iter().any(|e| e.contains("MovedValueUsed")),
            "{errors:?}"
        );
        assert!(
            !errors.iter().any(|e| e.contains("Mismatch")),
            "alias lost substitution: {errors:?}"
        );
    }
}

#[test]
fn alias_preserves_linear_must_consume_constraint() {
    for reverse in [false, true] {
        let errors = errors_with_declarations(
            reverse,
            "public type linear Token is { public id: Int };",
            "public type Token is { pad: Int, id: Int };",
            "type Alias is alpha.Token; fn make() -> Alias { alpha.Token { id: 1 } } fn probe() { let token = make(); }",
        );
        assert!(
            !errors.is_empty() && errors.iter().all(|e| e.contains("LinearNotConsumed")),
            "{errors:?}"
        );
    }
}

#[test]
fn discarded_results_keep_the_declared_consumption_obligation() {
    let alpha = "public type linear Token is { public id: Int };";
    let beta = "public type affine Token is { public id: Int };";
    let prelude = "type Alias is alpha.Token;
        fn make() -> Alias { alpha.Token { id: 1 } }
        fn identity<T>(value: T) -> T { value }";
    for reverse in [false, true] {
        for body in ["make();", "let _ = make();", "identity(make());"] {
            let source = format!("{prelude} fn probe() {{ {body} }}");
            let reported = errors_with_declarations(reverse, alpha, beta, &source);
            assert!(!reported.is_empty() && reported.iter().all(|e| e.contains("LinearNotConsumed")),
                "reverse={reverse} body={body} errors={reported:?}");
        }
        for source in [
            "fn probe() -> Alias { identity(make()) }",
            "fn probe() { beta.Token { id: 3 }; }",
            "fn probe() -> Alias { let item = make(); { let _ = &item; } identity(item) }",
        ] {
            let source = format!("{prelude} {source}");
            let reported = errors_with_declarations(reverse, alpha, beta, &source);
            assert!(reported.is_empty(), "reverse={reverse} source={source} errors={reported:?}");
        }
    }
}

#[test]
fn owned_fields_preserve_linear_obligations_and_phantom_arguments_do_not() {
    let alpha = "public type linear Token is { public id: Int };";
    let beta = "public type Token is { public id: Int };";
    let shapes = "type Parcel<T> is { item:T };
        type Borrower<T> is { item:&T };
        type Phantom<T> is { number:Int };
        type Nested<T> is { inner:Parcel<T> };
        type Fixed is { item:alpha.Token };
        fn make() -> alpha.Token { alpha.Token { id:4 } }";
    for reverse in [false, true] {
        for body in [
            "fn probe() { (make(), 5); }",
            "fn probe() { let unused = [make()]; }",
            "fn probe() { let _ = Fixed { item:make() }; }",
            "fn probe() { let unused = Nested { inner:Parcel { item:make() } }; }",
        ] {
            let errors = errors_with_declarations(reverse, alpha, beta, &format!("{shapes} {body}"));
            assert!(!errors.is_empty() && errors.iter().all(|e| e.contains("LinearNotConsumed")),
                "reverse={reverse} {body}: {errors:?}");
        }
        for body in [
            "fn probe(input:&alpha.Token) { Borrower { item:input }; }",
            "fn probe() { let phantom:Phantom<alpha.Token> = Phantom { number:2 }; }",
            "fn probe() { Parcel { item:beta.Token { id:4 } }; }",
            "fn probe() -> Parcel<alpha.Token> { let owned = Parcel { item:make() }; owned }",
            "fn probe() -> alpha.Token { let wrapped = Parcel { item:make() }; let Parcel { item } = wrapped; item }",
        ] {
            let errors = errors_with_declarations(reverse, alpha, beta, &format!("{shapes} {body}"));
            assert!(errors.is_empty(), "reverse={reverse} {body}: {errors:?}");
        }
    }
}

fn inline_errors(source: &str) -> Vec<String> {
    let mut checker = TypeChecker::new();
    let module = parse(source);
    let mut errors = Vec::new();
    for item in &module.items {
        if matches!(item.kind, ItemKind::Module(_) | ItemKind::Mount(_)) {
            if let Err(e) = checker.check_item(item) {
                errors.push(format!("{e:?}"));
            }
        }
    }
    for item in &module.items {
        if let ItemKind::Function(decl) = &item.kind {
            if let Err(e) = checker.register_function_signature(decl) {
                errors.push(format!("{e:?}"));
            }
        }
    }
    for item in &module.items {
        if let ItemKind::Function(_) = &item.kind {
            if let Err(e) = checker.check_item(item) {
                errors.push(format!("{e:?}"));
            }
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| format!("{e:?}")),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| format!("{e:?}")),
    );
    errors
}

#[test]
fn mounted_ordinary_sibling_does_not_acquire_affine_constraint() {
    let alpha = "module alpha { public type affine Token is { id: Int }; }";
    let beta = "module beta { public type Token is { pad: Int, id: Int }; }";
    for prefix in [format!("{alpha} {beta}"), format!("{beta} {alpha}")] {
        let source = format!(
            "{prefix} mount beta.{{Token}}; fn consume(x: Token) {{}} fn probe(x: Token) {{ consume(x); consume(x); }}"
        );
        let errors = inline_errors(&source);
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn mounted_affine_sibling_retains_constraint() {
    let alpha = "module alpha { public type affine Token is { id: Int }; }";
    let beta = "module beta { public type Token is { pad: Int, id: Int }; }";
    for prefix in [format!("{alpha} {beta}"), format!("{beta} {alpha}")] {
        let source = format!(
            "{prefix} mount alpha.{{Token}}; fn consume(x: Token) {{}} fn probe(x: Token) {{ consume(x); consume(x); }}"
        );
        let errors = inline_errors(&source);
        assert!(
            errors.iter().any(|e| e.contains("MovedValueUsed")),
            "{errors:?}"
        );
    }
}

#[test]
fn inline_qualified_siblings_keep_their_resource_identity() {
    let alpha = "module alpha { public type affine Token is { id: Int }; }";
    let beta = "module beta { public type Token is { pad: Int, id: Int }; }";
    for prefix in [format!("{alpha} {beta}"), format!("{beta} {alpha}")] {
        let ordinary = inline_errors(&format!(
            "{prefix} fn consume(x: beta.Token) {{}} fn probe(x: beta.Token) {{ consume(x); consume(x); }}"
        ));
        assert!(ordinary.is_empty(), "{ordinary:?}");
        let affine = inline_errors(&format!(
            "{prefix} fn consume(x: alpha.Token) {{}} fn probe(x: alpha.Token) {{ consume(x); consume(x); }}"
        ));
        assert!(
            affine.iter().any(|e| e.contains("MovedValueUsed")),
            "{affine:?}"
        );
    }
}

#[test]
fn generic_ordinary_alias_does_not_borrow_foreign_affine_mode() {
    for reverse in [false, true] {
        let errors = errors_with_declarations(
            reverse,
            "public type affine Token<T> is { value: T };",
            "public type Token<T> is { pad: Int, value: T };",
            "type Alias<T> is beta.Token<T>; fn consume(x: Alias<Int>) {} fn probe(x: Alias<Int>) { consume(x); consume(x); }",
        );
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn mounted_generic_alias_keeps_the_declaring_target_in_both_orders() {
    let alpha = "module alpha { public type affine Token<T> is { value: T }; public type Alias<T> is Token<T>; }";
    let beta = "module beta { public type Token<T> is { pad: Int, value: T }; public type Alias<T> is Token<T>; }";
    for prefix in [format!("{alpha} {beta}"), format!("{beta} {alpha}")] {
        let ordinary = inline_errors(&format!(
            "{prefix} mount beta.{{Alias}}; fn consume(x: Alias<Int>) {{}} fn probe(x: Alias<Int>) {{ consume(x); consume(x); }}"
        ));
        assert!(ordinary.is_empty(), "{ordinary:?}");
        let affine = inline_errors(&format!(
            "{prefix} mount alpha.{{Alias}}; fn consume(x: Alias<Int>) {{}} fn probe(x: Alias<Int>) {{ consume(x); consume(x); }}"
        ));
        assert!(
            affine.iter().any(|e| e.contains("MovedValueUsed")),
            "{affine:?}"
        );
        assert!(!affine.iter().any(|e| e.contains("Mismatch")), "{affine:?}");
    }
}

#[test]
fn mounted_generic_alias_unifies_with_its_qualified_target() {
    let alpha = "module alpha { public type affine Token<T> is { value: T }; public type Alias<T> is Token<T>; }";
    let beta = "module beta { public type Token<T> is { pad: Int, value: T }; public type Alias<T> is Token<T>; }";
    for prefix in [format!("{alpha} {beta}"), format!("{beta} {alpha}")] {
        let errors = inline_errors(&format!(
            "{prefix} mount alpha.{{Alias}}; fn consume(x: alpha.Token<Int>) {{}} fn probe(x: Alias<Int>) {{ consume(x); }}"
        ));
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn canonical_heap_is_single_owner_and_unrelated_heap_stays_reusable() {
    let mut owner = parse(include_str!("../../../core/base/memory.vr"));
    owner.items.retain(|item| matches!(&item.kind, ItemKind::Type(decl) if decl.name.as_str() == "Heap"));
    assert_eq!(owner.items.len(), 1);

    for (source, refused) in [
        ("fn take(item: core.base.memory.Heap<Int>) {} fn probe(item: core.base.memory.Heap<Int>) { take(item); take(item); }", true),
        ("fn read(item: &core.base.memory.Heap<Int>) {} fn take(item: core.base.memory.Heap<Int>) {} fn probe(item: core.base.memory.Heap<Int>) { read(&item); read(&item); take(item); }", false),
        ("fn take(item: foreign.Heap<Int>) {} fn probe(item: foreign.Heap<Int>) { take(item); take(item); }", false),
    ] {
        for reverse in [false, true] {
            let mut checker = TypeChecker::new();
            let other = parse("public type Heap<T> is { value: T };");
            for (module, path) in if reverse {
                [(&other, "foreign"), (&owner, "core.base.memory")]
            } else {
                [(&owner, "core.base.memory"), (&other, "foreign")]
            } {
                declarations(&mut checker, module, path);
            }
            let client = parse(source);
            checker.set_current_module_path("consumer");
            for item in &client.items {
                if let ItemKind::Function(decl) = &item.kind {
                    checker.register_function_signature(decl).unwrap();
                }
            }
            let mut errors = verum_common::List::new();
            for item in &client.items {
                if let Err(error) = checker.check_item(item) { errors.push(format!("{error:?}")); }
            }
            errors.extend(checker.take_deferred_errors().iter().map(|error| format!("{error:?}")));
            errors.extend(checker.diagnostic_sources().iter().map(|error| format!("{error:?}")));
            if refused {
                assert!(errors.iter().any(|error| error.contains("MovedValueUsed")), "{source}: {errors:?}");
            } else {
                assert!(errors.is_empty(), "{source}: {errors:?}");
            }
        }
    }
}
