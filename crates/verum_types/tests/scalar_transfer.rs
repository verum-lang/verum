//! T5399: diagnose only contradictions proved by the selected operation.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

const DECL: &str = r#"unsafe fn transfer<S, D>(value: S) -> D { @intrinsic("bitcast", value) }"#;

fn errors(source: &str) -> List<Text> {
    let module = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("example");
    let mut errors = List::new();
    let setup = checker.with_prepared_module(&module, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&module));
    });
    errors.extend(setup);
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|e| format!("{} {e}", e.to_diagnostic().code().unwrap_or("unclassified")).into())
        .collect()
}

#[test]
fn explicit_and_contextually_inferred_widths_must_agree() {
    for value in ["transfer<Int32,UInt64>(x)", "transfer(x)"] {
        let got = errors(&format!(
            "{DECL} fn convert(x:Int32)->UInt64 {{ unsafe {{ {value} }} }}"
        ));
        assert!(
            got.iter().any(|e| e.starts_with("E0444 ")
                && e.contains("equal scalar widths")
                && e.contains("Int32")
                && e.contains("UInt64")),
            "{value}: {got:?}"
        );
    }
}

#[test]
fn equal_widths_unresolved_witnesses_and_homonyms_are_preserved() {
    for program in [
        "fn convert(x:Float32)->UInt32 { unsafe { transfer<Float32,UInt32>(x) } }",
        "fn convert(x:Int64)->UInt64 { unsafe { transfer(x) } }",
        "unsafe fn relay<S,D>(x:S)->D { transfer<S,D>(x) }",
        "fn bitcast(x:Int32)->UInt64 {8u64} fn convert(x:Int32)->UInt64 {bitcast(x)}",
    ] {
        let got = errors(&format!("{DECL} {program}"));
        assert!(got.is_empty(), "{program}: {got:?}");
    }
}

#[test]
fn argument_and_unsafe_errors_take_priority() {
    for (program, code) in [
        (
            "fn convert(x:Int32)->UInt64 { unsafe { transfer<Int32,UInt64>(true) } }",
            "E400 ",
        ),
        (
            "fn convert(x:Int32)->UInt64 { transfer<Int32,UInt64>(x) }",
            "E707 ",
        ),
    ] {
        let got = errors(&format!("{DECL} {program}"));
        assert!(
            got.iter().any(|e| e.starts_with(code)) && !got.iter().any(|e| e.starts_with("E0444 ")),
            "{program}: {got:?}"
        );
    }
}

#[test]
fn representation_evidence_cannot_be_inferred_from_storage_size() {
    let transfer = r#"fn move_bits<S, D>(x:S) -> D { @intrinsic("transmute", x) }"#;
    for (source, target) in [
        ("Int", "Bool"),
        ("Char", "UInt32"),
        ("Float64", "UInt32"),
        ("&Int", "Int"),
        ("Int", "*const Int"),
        ("(Int,Int)", "Int128"),
        ("Text", "Int"),
    ] {
        let got = errors(&format!(
            "{transfer} fn convert(x:{source}) -> {target} {{ move_bits(x) }}"
        ));
        assert!(
            got.iter().any(|e| e.starts_with("E0444 ")),
            "{source} to {target}: {got:?}"
        );
    }
    for body in [
        "fn numeric(x:Float32) -> UInt32 { move_bits(x) }",
        "fn forward<S,D>(x:S) -> D { move_bits<S,D>(x) }",
        "fn transmute(x:Text) -> Int { 42 } fn convert(x:Text) -> Int { transmute(x) }",
    ] {
        let got = errors(&format!("{transfer} {body}"));
        assert!(got.is_empty(), "{body}: {got:?}");
    }
}
