//! T4086 regression tests: nominal record field initializers must be checked
//! against their declared types across explicit/shorthand fields, warnings,
//! generic substitution, `..base` spreads, structural returns, and local
//! shadowing of unit variants.

use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

fn check_module_errors(source: &str) -> List<Text> {
    check_with_providers(source, &[])
}

fn check_with_providers(source: &str, providers: &[(&str, &str)]) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (owner, body) in providers.iter().chain(std::iter::once(&("probe", source))) {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = VerumParser::new()
            .parse_module_str(body, file)
            .expect("valid Verum syntax");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        let mut info = ModuleInfo::new(id, path, ast, file, (*body).into());
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path("probe").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_module_registry_direct(registry.clone());
    checker.set_current_module_path("probe");
    let mut errors = checker.prepare_module_declarations(&module.ast);
    for item in &module.ast.items {
        if let Err(err) = checker.check_item(item) {
            errors.push(err);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|err| format!("{err:?}").into())
        .collect()
}

#[test]
fn rejects_wrong_field_types_explicit_and_shorthand_in_both_directions() {
    for src in [
        r#"
        type Sample is { public n: Int };
        fn bad() -> Sample { Sample { n: "wrong" } }
        "#,
        r#"
        type Sample is { public n: Int };
        fn bad() { let _s = Sample { n: "wrong" }; }
        "#,
        r#"
        type Sample is { public n: Int };
        fn bad() -> Sample { let n = "wrong"; Sample { n } }
        "#,
        r#"
        type Sample is { public n: Int };
        fn bad() { let n = "wrong"; let _s = Sample { n }; }
        "#,
        r#"
        type Batch<T> is { public label: T, public count: Int };
        fn bad() -> Batch<Int> { Batch { label: "wrong", count: 1 } }
        "#,
        r#"
        type Batch<T> is { public label: T, public count: Int };
        fn bad() -> Batch<Int> { let label = "wrong"; Batch { label, count: 1 } }
        "#,
    ] {
        let errors = check_module_errors(src);
        assert!(
            !errors.is_empty(),
            "expected field type mismatch error for:\n{src}"
        );
    }
}

#[test]
fn warning_inside_field_initializer_does_not_silence_type_mismatch() {
    // `1;` emits W_NOEFFECT into `diagnostics` without adding to `diagnostic_sources`.
    // The subsequent `"wrong"` mismatch against `Int` MUST still be reported.
    for src in [
        r#"
        type Sample is { public n: Int };
        fn bad() -> Sample { Sample { n: { 1; "wrong" } } }
        "#,
        r#"
        type Sample is { public n: Int };
        fn bad() { let _s = Sample { n: { 1; "wrong" } }; }
        "#,
    ] {
        let errors = check_module_errors(src);
        assert!(
            !errors.is_empty(),
            "warning must not silence field mismatch for:\n{src}"
        );
    }
}

#[test]
fn spread_in_synth_position_checks_base_nominal_and_generic_types() {
    let cross_type = r#"
        type A is { public n: Int };
        type B is { public n: Text };
        fn bad(b: B) { let _a = A { ..b }; }
    "#;
    assert!(
        !check_module_errors(cross_type).is_empty(),
        "cross-type spread `A {{ ..b }}` must be rejected"
    );

    let generic_mismatch = r#"
        type Pair<T> is { public x: T, public y: T };
        fn bad(p: Pair<Int>) { let _q = Pair { x: "wrong", ..p }; }
    "#;
    assert!(
        !check_module_errors(generic_mismatch).is_empty(),
        "mismatched generic spread `Pair {{ x: \"wrong\", ..p }}` must be rejected"
    );

    let valid_spread = r#"
        type Pair<T> is { public x: T, public y: T };
        fn ok(p: Pair<Int>) -> Pair<Int> { let q = Pair { x: 42, ..p }; q }
    "#;
    let ok_errors = check_module_errors(valid_spread);
    assert!(
        ok_errors.is_empty(),
        "valid generic spread failed unexpectedly: {ok_errors:?}"
    );
}

#[test]
fn nominal_record_against_structural_return_checks_field_types_and_presence() {
    let wrong_field_ty = r#"
        type Sample is { public n: Int };
        fn bad() -> ({ n: Text }) { Sample { n: 42 } }
    "#;
    assert!(
        !check_module_errors(wrong_field_ty).is_empty(),
        "nominal->structural conversion with mismatched field type must be rejected"
    );

    let missing_field = r#"
        type Sample is { public n: Int };
        fn bad() -> ({ missing: Bool }) { Sample { n: 42 } }
    "#;
    assert!(
        !check_module_errors(missing_field).is_empty(),
        "nominal->structural conversion with missing structural field must be rejected"
    );

    let valid_structural = r#"
        type Sample is { public n: Int };
        fn ok() -> ({ n: Int }) { Sample { n: 42 } }
    "#;
    let ok_errors = check_module_errors(valid_structural);
    assert!(
        ok_errors.is_empty(),
        "valid nominal->structural conversion failed unexpectedly: {ok_errors:?}"
    );
}

#[test]
fn local_binding_shadowing_unit_variant_is_typechecked_in_shorthand() {
    let shadowed_bad = r#"
        type Mode is On | Off;
        type Cfg is { public Off: Mode };
        fn bad() -> Cfg {
            let Off = "wrong";
            Cfg { Off }
        }
    "#;
    assert!(
        !check_module_errors(shadowed_bad).is_empty(),
        "local `Off: Text` shadowing `Mode.Off` must not satisfy `Mode` in shorthand"
    );

    let valid_variant = r#"
        type Mode is On | Off;
        type Cfg is { public mode: Mode };
        fn ok() -> Cfg { Cfg { mode: Off } }
    "#;
    let ok_errors = check_module_errors(valid_variant);
    assert!(
        ok_errors.is_empty(),
        "unshadowed unit variant failed unexpectedly: {ok_errors:?}"
    );
}

#[test]
fn imported_nominal_records_check_field_types_and_privacy() {
    let provider = r#"
        public type Sample is { public n: Int };
        public type Batch<T> is { public label: T, public count: Int };
        public type Sealed is { secret: Int };
    "#;
    let bad_imported = r#"
        mount models.{Sample, Batch};
        fn bad_non_generic() -> Sample { Sample { n: "wrong" } }
        fn bad_generic() -> Batch<Int> { Batch { label: "wrong", count: 1 } }
    "#;
    let errs = check_with_providers(bad_imported, &[("models", provider)]);
    assert!(
        errs.len() >= 2,
        "expected both imported non-generic and generic record mismatches, got: {errs:?}"
    );

    let bad_private = r#"
        mount models.Sealed;
        fn bad_priv() -> Sealed { Sealed { secret: 1 } }
    "#;
    let priv_errs = check_with_providers(bad_private, &[("models", provider)]);
    assert!(
        priv_errs.iter().any(|e| e.contains("Visibility")),
        "expected E202 visibility error for private imported record, got: {priv_errs:?}"
    );

    let ok_imported = r#"
        mount models.{Sample, Batch};
        fn ok_non_generic() -> Sample { Sample { n: 42 } }
        fn ok_generic() -> Batch<Int> { Batch { label: 7, count: 1 } }
    "#;
    let ok_errs = check_with_providers(ok_imported, &[("models", provider)]);
    assert!(
        ok_errs.is_empty(),
        "valid imported nominal record construction failed unexpectedly: {ok_errs:?}"
    );
}
