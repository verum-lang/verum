//! `<` on a type that declares no ordering compiles to a POINTER
//! comparison, so the answer is where the values happen to be allocated:
//! consistent inside a process, inverted between processes (T1017).
//!
//! W0506 says so. Its FIRST version also said so about `UInt64`, `Int32`,
//! `USize` and every other sized numeric alias — 140 times over 200 core/
//! files, all of them wrong. A sized alias is a `Type::Named`, not
//! `Type::Int`, and the runtime orders it natively; a ten-run probe on
//! `UInt64 < UInt64` gives the right answer ten times out of ten.
//!
//! The warning was reporting the CHECKER's gap as the author's mistake —
//! and the 140 read as confirmation that the check worked. **Many identical
//! findings in one place mean ONE cause, not many.**
//!
//! What was missing was not the check but its second half: there was a
//! control for FIRING and none for STAYING SILENT. A detector that shouts
//! at everything is indistinguishable from a working one.
//!
//! Task: T1017 / T1046.

use verum_common::Text;
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;

fn warnings(code: &str) -> Text {
    let mut parser = Parser::new(code);
    let module = parser.parse_module().expect("parse");
    let mut checker = TypeChecker::new();
    checker.register_builtins();
    let mut errors = checker.prepare_module_declarations(&module);
    let mut out = Text::new();
    for item in &module.items {
        if let Err(e) = checker.check_item(item) {
            errors.push(e);
        }
    }
    errors.extend(checker.take_deferred_errors());
    assert!(errors.is_empty(), "{code}: {errors:?}");
    for d in checker.diagnostics().iter() {
        assert!(!d.is_error(), "{code}: {d:?}");
        out.push_str(&format!("{:?} ", d.code()));
    }
    out
}

/// FIRES: a record with no ordering, compared. This is the real defect.
#[test]
fn a_record_with_no_ordering_is_warned_about() {
    let w = warnings(
        "\
type Id is { v: Int };
fn f() -> Bool {
    let a = Id { v: 1 };
    let b = Id { v: 2 };
    a < b
}
",
    );
    assert!(
        w.contains("W0506"),
        "comparing a record with no ordering compiles to a pointer \
         comparison and must be warned about; got: {w}"
    );
}

/// STAYS SILENT: sized numeric aliases. This is the half that was missing,
/// and its absence let 140 false positives ship.
#[test]
fn sized_numeric_aliases_are_not_warned_about() {
    for ty in [
        "UInt64", "Int32", "UInt32", "USize", "UInt16", "UInt8", "Int16", "Int64", "ISize",
        "Float32", "Float64", "Byte",
    ] {
        let w = warnings(&format!(
            "fn f(a: {ty}, b: {ty}) -> Bool {{ a < b }}\n"
        ));
        assert!(
            !w.contains("W0506"),
            "`{ty}` is ordered natively by the runtime — warning about it \
             reports the checker's own gap as the author's mistake; got: {w}"
        );
    }
}

#[test]
fn short_numeric_aliases_from_signatures_keep_value_ordering() {
    for name in [
        "U8", "U16", "U32", "U64", "I8", "I16", "I32", "I64", "F32", "F64", "USize", "ISize",
    ] {
        let diagnostics = warnings(&format!(
            "fn increases(first: {name}, second: {name}) -> Bool {{ second > first }}"
        ));
        assert!(diagnostics.is_empty(), "{name}: {diagnostics}");
    }
}

/// STAYS SILENT: a type that DOES declare an ordering.
#[test]
fn a_type_with_ord_is_not_warned_about() {
    let w = warnings(
        "\
type Ordering is Less | Equal | Greater;
type Ord is protocol {
    fn cmp(&self, other: &Self) -> Ordering;
};
type Id is { v: Int };
implement Ord for Id {
    fn cmp(&self, other: &Id) -> Ordering {
        if self.v < other.v { Ordering.Less }
        else if self.v > other.v { Ordering.Greater }
        else { Ordering.Equal }
    }
}
fn f() -> Bool {
    let a = Id { v: 1 };
    let b = Id { v: 2 };
    a < b
}
",
    );
    assert!(
        !w.contains("W0506"),
        "a declared ordering is exactly what the warning asks for; got: {w}"
    );
}

#[test]
fn ord_with_key_does_not_supply_an_ordering() {
    let w = warnings(
        "\
type Ord is protocol {
    fn key(&self) -> Int;
};
type Id is { v: Int };
implement Ord for Id {
    fn key(&self) -> Int { self.v }
}
fn f(a: Id, b: Id) -> Bool { a < b }
",
    );
    assert!(w.contains("W0506"), "{w}");
}

#[test]
fn ord_with_wrong_result_does_not_supply_an_ordering() {
    let w = warnings(
        "\
type Ord is protocol {
    fn cmp(&self, other: &Self) -> Int;
};
type Id is { v: Int };
implement Ord for Id {
    fn cmp(&self, other: &Id) -> Int { self.v - other.v }
}
fn f(a: Id, b: Id) -> Bool { a < b }
",
    );
    assert!(w.contains("W0506"), "{w}");
}

#[test]
fn ord_with_wrong_argument_does_not_supply_an_ordering() {
    let w = warnings(
        "\
type Ordering is Less | Equal | Greater;
type Ord is protocol {
    fn cmp(&self, other: &Int) -> Ordering;
};
type Id is { v: Int };
implement Ord for Id {
    fn cmp(&self, other: &Int) -> Ordering { Ordering.Less }
}
fn f(a: Id, b: Id) -> Bool { a < b }
",
    );
    assert!(w.contains("W0506"), "{w}");
}

#[test]
fn ord_with_missing_tags_does_not_supply_an_ordering() {
    let w = warnings(
        "\
type Ordering is Up | Down;
type Ord is protocol {
    fn cmp(&self, other: &Self) -> Ordering;
};
type Id is { v: Int };
implement Ord for Id {
    fn cmp(&self, other: &Id) -> Ordering { Ordering.Up }
}
fn f(a: Id, b: Id) -> Bool { a < b }
",
    );
    assert!(w.contains("W0506"), "{w}");
}
