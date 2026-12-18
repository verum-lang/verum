//! Direct field borrows transfer their existing exclusive loan to the result.
use verum_common::{List, Maybe, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

fn check(source: &str, conflict: Maybe<(&str, bool)>) {
    let module = Parser::new(source).parse_module().expect("source grammar");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("sample");
    let mut errors = List::new();
    let declarations = checker.with_prepared_module(&module, |checker| {
        errors = checker.check_prepared_module_bodies(&module);
    });
    assert!(declarations.is_empty(), "{source}: {declarations:?}");
    errors.extend(checker.take_deferred_errors());
    let mut found = errors.iter().chain(checker.diagnostic_sources());
    match conflict {
        None => {
            let messages: List<Text> = found.map(|error| error.to_string().into()).collect();
            assert!(messages.is_empty(), "{source}: {messages:?}");
        }
        Some((name, mutable)) => assert!(
            found.any(|error| matches!(error, TypeError::BorrowConflict {
                var, existing_is_mut: true, new_is_mut, existing_borrow_span, new_borrow_span,
            } if var.as_str() == name && *new_is_mut == mutable
                && existing_borrow_span.end <= new_borrow_span.start)),
            "{source}: {errors:?}, {:?}",
            checker.diagnostic_sources()
        ),
    }
}

#[test]
fn a_literal_can_store_separate_exclusive_loans_but_not_duplicate_one() {
    let head = "type Pair is { left: &mut Int, right: &mut Int };
        fn probe() {let mut x = 1; let mut y = 2;";
    let distinct = "let value = Pair { left: &mut x, right: &mut y };";
    check(
        &format!("{head} {distinct} *value.left + *value.right; }}"),
        None,
    );
    check(
        &format!("{head} {} }}", distinct.replace("&mut y", "&mut x")),
        Some(("x", true)),
    );
    for name in ["x", "y"] {
        for (op, mutable) in [("&", false), ("&mut ", true)] {
            check(
                &format!(
                    "{head} {distinct} let alias = {op}{name}; *value.left + *value.right; }}"
                ),
                Some((name, mutable)),
            );
        }
    }
}

#[test]
fn a_variant_keeps_the_loan_of_its_mutable_subslice() {
    let head =
        "type IoOp is Read { public fd: Int32, public buf: &mut [Byte], public offset: Int64 }
            | Close { public fd: Int32 };
        fn probe() { let mut buffer: [Byte; 2] = [3, 5];
        let read = IoOp.Read { fd: 11, buf: &mut buffer[..], offset: 7 };";
    let tail = "match read { IoOp.Read { fd, buf, offset } => fd, IoOp.Close { fd } => fd }; }";
    check(&format!("{head} {tail}"), None);
    for (op, mutable) in [("&", false), ("&mut ", true)] {
        check(
            &format!("{head} let alias = {op}buffer[..]; {tail}"),
            Some(("buffer", mutable)),
        );
        let in_arm = tail.replace(
            "offset } => fd,",
            &format!("offset }} => {{ let alias = {op}buffer[..]; fd }},"),
        );
        check(&format!("{head} {in_arm}"), Some(("buffer", mutable)));
    }
}

#[test]
fn an_earlier_live_holder_cannot_authorize_a_second_acquisition() {
    let source = "type Ref is { value: &mut Int };
        fn probe() { let mut n = 1; let a = &mut n; let b = Ref { value: &mut n }; *a; }";
    check(source, Some(("n", true)));
}

#[test]
fn stored_loans_keep_exact_projections() {
    let head = "type Ref is { value: &mut Int };
        type Root is { a: Int, b: Int };
        fn probe() { let mut r = Root { a: 1, b: 2 };
        let value = Ref { value: &mut r.a };";
    let tail = "*value.value; }";
    check(&format!("{head} let alias = &mut r.b; {tail}"), None);
    for place in ["r", "r.a"] {
        check(
            &format!("{head} let alias = &mut {place}; {tail}"),
            Some(("r", true)),
        );
    }
}

#[test]
fn transferring_a_checked_address_does_not_make_it_shared() {
    let source = "type Ref is { value: &checked mut Int };
        fn probe() { let mut n = 1; let value = Ref { value: &checked mut n }; *value.value; }";
    check(source, None);
    check(
        &source.replace("*value.value;", "let alias = &n; *value.value;"),
        Some(("n", false)),
    );
}
