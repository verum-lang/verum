use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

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

fn accepts(source: &str) {
    let got = errors(source);
    assert!(got.is_empty(), "{source}: {got:?}");
}

fn mismatch(source: &str, first: &str, second: &str) {
    let got = errors(source);
    assert!(
        got.iter()
            .any(|msg| msg.starts_with("E400 ") && msg.contains(first) && msg.contains(second)),
        "{source}: {got:?}"
    );
}

#[test]
fn inferred_boolean_and_integer_disagree_in_both_directions() {
    for expr in ["x == 0", "0 == x", "x != 1", "1 != x"] {
        mismatch(
            &format!("fn f(x: Bool) -> Bool {{ {expr} }}"),
            "Bool",
            "Int",
        );
    }
    for source in [
        "fn f(x: &Bool) -> Bool { x != 1 }",
        "fn f(x: Bool, y: Int) -> Bool { let invalid = x == y; invalid }",
        "fn f(x: Int) -> Bool { x < 5 == 0 }",
        "fn flag() -> Bool { false } fn f() -> Bool { flag() != 0 }",
        "fn flag() -> Bool { true } fn f() -> Bool { let x = flag(); if x == 0 { true } else { false } }",
    ] {
        mismatch(source, "Bool", "Int");
    }
}

#[test]
fn declared_foreign_result_is_checked_as_an_ordinary_value() {
    for (result, test, valid) in [
        ("Bool", "status == 0", false),
        ("Bool", "0 != status", false),
        ("Bool", "status == false", true),
        ("Int32", "status == 0", true),
        ("Int32", "0 != status", true),
    ] {
        let source = format!(
            r#"
            @repr(C)
            type SecurityAttributes is {{
                length: UInt32,
                security_descriptor: *mut Byte,
                inherit_handle: Int32,
            }};
            @ffi("kernel32.dll")
            extern "system" {{
                fn CreateDirectoryW(path: &unsafe UInt16, attributes: &unsafe SecurityAttributes) -> {result};
            }}
            fn f(path: &unsafe UInt16, attributes: &unsafe SecurityAttributes) -> Bool {{
                let status = unsafe {{ CreateDirectoryW(path, attributes) }};
                if {test} {{ true }} else {{ false }}
            }}
        "#
        );
        if valid {
            accepts(&source);
        } else {
            mismatch(&source, "Bool", "Int");
        }
    }
}

#[test]
fn other_primitives_and_ordered_comparisons_require_compatible_types() {
    for op in ["==", "!=", "<", "<=", ">", ">="] {
        for expr in [format!("a {op} b"), format!("b {op} a")] {
            let source = format!("fn f(a: Int, b: Bool) -> Bool {{ {expr} }}");
            mismatch(&source, "Int", "Bool");
            let source = format!("fn f(a: Text, b: Int) -> Bool {{ {expr} }}");
            mismatch(&source, "Text", "Int");
        }
    }
    mismatch("fn f(a: Int, b: Int) -> Bool { a < b < 0 }", "Bool", "Int");
    mismatch("fn f(a: Char, b: Bool) -> Bool { a == b }", "Char", "Bool");
    mismatch(
        "fn f(a: Float, b: Bool) -> Bool { a != b }",
        "Float",
        "Bool",
    );
}

#[test]
fn valid_comparisons_keep_deref_coercions_and_associated_types() {
    for source in [
        "fn f(x: Bool) -> Bool { x == false }",
        "fn f(x: &Bool) -> Bool { true != x }",
        "fn f(x: &Int) -> Bool { x <= 5 }",
        "fn f(x: UInt64) -> Bool { 0 == x }",
        "fn f(x: UInt32) -> Bool { x != 0_u32 }",
        "fn f(x: UInt8) -> Bool { x >= 0 }",
        "fn f(x: Int32) -> Bool { 0 < x }",
        "fn f(x: Float32) -> Bool { x == 0.0 }",
        "fn f(x: Float64) -> Bool { 0.0 != x }",
        "fn f(x: Char, y: Text) -> Bool { x == y }",
        "type Rule is protocol { type Item; };
         fn f<T: Rule<Item=Bool>>(x: T.Item) -> Bool { x == false }",
    ] {
        accepts(source);
    }
}
