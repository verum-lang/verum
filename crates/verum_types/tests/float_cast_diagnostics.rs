//! Floating-point narrowing has a different contract from integer truncation.
use verum_ast::ItemKind;
use verum_common::{List, Text};
use verum_diagnostics::Severity;
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;

fn diagnostics(source: &str) -> List<verum_diagnostics::Diagnostic> {
    let module = Parser::new(source).parse_module().expect("source parses");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    for item in &module.items {
        if let ItemKind::Type(declaration) = &item.kind {
            checker
                .register_type_declaration(declaration)
                .expect("type declaration");
        }
    }
    for item in &module.items {
        if let ItemKind::Function(function) = &item.kind {
            checker
                .register_function_signature(function)
                .expect("signature");
        }
    }
    for item in &module.items {
        checker.check_item(item).expect("source typechecks");
    }
    let diagnostics = checker.diagnostics();
    let errors: List<_> = diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .collect();
    assert!(errors.is_empty(), "{errors:?}");
    diagnostics.clone()
}

fn warnings(source: &str) -> List<Text> {
    diagnostics(source)
        .iter()
        .filter(|d| d.severity() == Severity::Warning)
        .map(|d| Text::from(d.message()))
        .collect()
}

#[test]
fn uncertain_integer_cast_has_structured_range_guidance() {
    for ty in ["USize", "Int", "UInt64"] {
        let source = format!("fn measure(n: {ty}) -> Float {{ n as Float }}");
        let diagnostics = diagnostics(&source);
        let mut cast = diagnostics.iter().filter(|d| d.code() == Some("W0508"));
        let warning = cast.next().unwrap_or_else(|| panic!("{source}: {diagnostics:?}"));
        assert!(cast.next().is_none());
        assert_eq!(warning.severity(), Severity::Warning);
        assert!(warning.primary_span().is_some());
        assert!(warning.message().contains("may lose precision"));
        assert!(!warning.message().contains("implicit"));
        assert!(!warning.message().contains("to_f64"));
        assert!(warning.helps().iter().any(|h| h.message.contains("integers")));
        assert!(warning.notes().iter().any(|n| n.message.contains("2^53")));
    }
}

#[test]
fn integer_constants_above_the_consecutive_window_need_exact_significands() {
    for (value, expected) in [
        ("9007199254740992", false),
        ("9007199254740993", true),
        ("9007199254740994", false),
        ("18014398509481986", true),
        ("18014398509481988", false),
        ("9223372036854775807", true),
    ] {
        let source = format!("fn measure() -> Float {{ {value} as Float }}");
        assert_eq!(
            diagnostics(&source).iter().any(|d| d.code() == Some("W0508")),
            expected,
            "{source}"
        );
    }
}

#[test]
fn float_narrowing_warns_about_precision_and_range_without_integer_rounding_help() {
    for (from, to) in [("Float", "Float32"), ("Float64", "Float32"), ("F64", "F32")] {
        let source = format!("fn narrow(x: {from}) -> {to} {{ x as {to} }}");
        let warnings = warnings(&source);
        assert_eq!(warnings.len(), 1, "{source}: {warnings:?}");
        assert!(
            warnings[0].contains("precision") && warnings[0].contains("range"),
            "{warnings:?}"
        );
        for wrong in [
            "truncates toward zero",
            ".trunc()",
            ".floor()",
            ".ceil()",
            ".round()",
        ] {
            assert!(!warnings[0].contains(wrong), "{warnings:?}");
        }
    }
}

#[test]
fn lossless_float_widening_and_same_width_aliases_do_not_warn() {
    for (from, to) in [
        ("Float32", "Float"),
        ("Float32", "Float64"),
        ("Float", "Float64"),
        ("Float64", "Float"),
    ] {
        let source = format!("fn widen(x: {from}) -> {to} {{ x as {to} }}");
        assert!(warnings(&source).is_empty(), "{source}");
    }
}

#[test]
fn float_to_integer_keeps_its_distinct_truncation_diagnostic() {
    for to in ["Int", "Int32"] {
        let source = format!("fn integer(x: Float) -> {to} {{ x as {to} }}");
        let warnings = warnings(&source);
        assert_eq!(warnings.len(), 1, "{source}: {warnings:?}");
        assert!(
            warnings[0].contains("truncates toward zero"),
            "{warnings:?}"
        );
        assert!(warnings[0].contains(".trunc()"), "{warnings:?}");
    }
}

#[test]
fn declared_float_alias_uses_the_resolved_narrowing_contract() {
    let warnings = warnings("type Small is Float32; fn narrow(x: Float) -> Small { x as Small }");
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert!(
        warnings[0].contains("precision") && warnings[0].contains("range"),
        "{warnings:?}"
    );
    assert!(
        !warnings[0].contains("truncates toward zero"),
        "{warnings:?}"
    );
}
