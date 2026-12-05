//! T1602: source diagnostics agree with consuming local initialization.
use verum_ast::ItemKind;
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::infer::TypeChecker;

fn diagnostics(source: &str) -> List<Text> {
    let ast = Parser::new(source)
        .parse_module()
        .expect("grammar-valid source");
    let mut checker = TypeChecker::new();
    for item in &ast.items {
        if let ItemKind::Type(decl) = &item.kind {
            checker.register_type_declaration(decl).unwrap();
        }
    }
    for item in &ast.items {
        if let ItemKind::Function(decl) = &item.kind {
            checker.register_function_signature(decl).unwrap();
        }
    }
    let mut errors = List::new();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(Text::from(format!("{error:?}")));
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("{e:?}"))),
    );
    errors
}
const RESOURCE: &str = "type affine Token is { value: Int };";

#[test]
fn forgetting_consumes_an_affine_value_exactly_once() {
    for call in [
        "@forget(token)",
        r#"@intrinsic("forget", token)"#,
        r#"@intrinsic("intrinsic_forget", token)"#,
    ] {
        let valid = format!("{RESOURCE} fn take(token: Token) {{ {call}; }}");
        let errors = diagnostics(&valid);
        assert!(errors.is_empty(), "{valid}: {errors:?}");

        let invalid = format!("{RESOURCE} fn take(token: Token) -> Int {{ {call}; token.value }}");
        let errors = diagnostics(&invalid);
        assert_eq!(errors.len(), 1, "{invalid}: {errors:?}");
        assert!(errors[0].contains("MovedValueUsed"), "{call}: {errors:?}");
    }
}

#[test]
fn a_destructured_record_cannot_be_passed_again() {
    for (owner, pattern) in [
        ("Packet", "Packet { first, .. }"),
        ("Envelope", "Envelope { nested: Packet { first, .. }, .. }"),
    ] {
        let source = format!(
            "{RESOURCE}
             type Packet is {{ first: Token, second: Token }};
             type Envelope is {{ nested: Packet, extra: Token }};
             fn take(value: {owner}) {{}}
             fn invalid(source: {owner}) -> Int {{
                 let {pattern} = source;
                 take(source);
                 first.value
             }}"
        );
        let errors = diagnostics(&source);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("MovedValueUsed") || e.contains("PartiallyMovedValue")),
            "{pattern}: {errors:?}"
        );
    }
}

#[test]
fn affine_source_is_unavailable_after_local_transfer() {
    for body in [
        "let moved = original; original.value",
        "if flag { let moved = original; } original.value",
        "let moved = original; let second = original; second.value",
    ] {
        let source: Text =
            format!("{RESOURCE} fn probe(original: Token, flag: Bool) -> Int {{ {body} }}").into();
        let errors = diagnostics(&source);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("MovedValueUsed") || e.contains("PartiallyMovedValue")),
            "{source}: {errors:?}"
        );
    }
}
#[test]
fn exclusive_moves_and_borrows_keep_their_source_rules() {
    for body in [
        "if flag { let moved = original; moved.value } else { let other = original; other.value }",
        "let borrowed = &original; borrowed.value + original.value",
    ] {
        let source: Text =
            format!("{RESOURCE} fn probe(original: Token, flag: Bool) -> Int {{ {body} }}").into();
        let errors = diagnostics(&source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}
#[test]
fn ordinary_copy_does_not_apply_affine_consumption() {
    let errors = diagnostics(
        "type Token is { value: Int }; fn probe(original: Token) -> Int { let copied = original; copied.value + original.value }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

const AGGREGATES: &str = "
    type affine Ticket is { number: Int };
    type Holder<T> is { entry: T };
    type Message<T> is Full { entry: T } | Empty;
    fn observe(holder: &Holder<Ticket>) -> Int { holder.entry.number }
";

#[test]
fn shorthand_and_explicit_fields_consume_the_same_affine_binding() {
    for field in ["entry", "entry: entry"] {
        for body in [
            format!("let first = Holder {{ {field} }}; let second = Holder {{ {field} }}; 0"),
            format!("let first: Holder<Ticket> = Holder {{ {field} }}; entry.number"),
            format!("let first: Message<Ticket> = Message.Full {{ {field} }}; entry.number"),
            format!("let first = Message.Full {{ {field} }}; entry.number"),
            format!("observe(&Holder {{ {field} }}); entry.number"),
        ] {
            let source: Text =
                format!("{AGGREGATES} fn check(entry: Ticket) -> Int {{ {body} }}").into();
            let errors = diagnostics(&source);
            assert!(
                errors
                    .iter()
                    .any(|e| e.contains("MovedValueUsed") || e.contains("PartiallyMovedValue")),
                "{source}: {errors:?}"
            );
        }
    }
}

#[test]
fn aggregate_fields_preserve_borrowed_and_copyable_values() {
    for body in [
        "fn one(entry: Ticket) -> Int { let holder = Holder { entry }; holder.entry.number }",
        "fn repeated(entry: Int) -> Int { let a = Holder { entry }; let b = Holder { entry }; a.entry + b.entry }",
        "fn borrowed(entry: &Ticket) -> Int { let a = Holder { entry }; let b = Holder { entry }; a.entry.number + b.entry.number }",
        "fn choices(entry: Ticket, flag: Bool) -> Message<Ticket> { if flag { Message.Full { entry } } else { Message.Full { entry } } }",
    ] {
        let source: Text = format!("{AGGREGATES} {body}").into();
        assert!(diagnostics(&source).is_empty(), "{source}");
    }
}
