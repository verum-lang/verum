//! Borrow conflicts depend on the lexical storage slot, even under shadowing.
use verum_ast::FileId;
use verum_common::{List, Maybe};
use verum_fast_parser::FastParser;
use verum_types::{TypeChecker, TypeError};

fn inspect(source: &str, inspect: impl FnOnce(&[&TypeError])) {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .expect("valid source");
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("sample");
    let mut body = List::new();
    let mut errors = checker.with_prepared_module(&module, |checker| {
        body = checker.check_prepared_module_bodies(&module);
    });
    errors.extend(body);
    errors.extend(checker.take_deferred_errors());
    let errors: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    inspect(errors.as_slice());
}

fn check(source: &str, expected: Maybe<(&str, bool)>) {
    inspect(source, |errors| {
        let Some((first, exclusive)) = expected else {
            assert!(errors.is_empty(), "{source}: {errors:?}");
            return;
        };
        let [
            TypeError::BorrowConflict {
                var,
                existing_borrow_span,
                existing_is_mut,
                new_borrow_span,
                new_is_mut: true,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(var.as_str(), "x");
        assert_eq!(*existing_is_mut, exclusive);
        let start = source.find(first).expect("first acquisition") + first.find('&').unwrap();
        assert_eq!(existing_borrow_span.start as usize, start, "{source}");
        assert!(new_borrow_span.start >= existing_borrow_span.end);
    });
}

#[test]
fn different_declarations_with_the_same_spelling_keep_distinct_loans() {
    for (op, exclusive) in [("&", false), ("&mut ", true), ("&checked mut ", true)] {
        let first = format!("let held={op}x");
        let head = format!("fn probe() {{ let mut x=1; {first};");
        let inner = "let mut x=2; let fresh=&mut x; *fresh;";
        check(&format!("{head} {{ {inner} }}; *held; }}"), None);
        check(&format!("{head} {inner} *held; }}"), None);
        check(
            &format!("{head} {{ let alias=&mut x; }}; *held; }}"),
            Some((&first, exclusive)),
        );
        check(
            &format!("{head} {{ {inner} }}; let alias=&mut x; *held; }}"),
            Some((&first, exclusive)),
        );
        let nested = inner.replace("*fresh;", "let alias=&mut x; *fresh;");
        check(
            &format!("{head} {{ {nested} }}; *held; }}"),
            Some(("let fresh=&mut x", true)),
        );
    }
}

#[test]
fn releasing_a_shadowing_holder_does_not_release_the_outer_borrow() {
    let source = "fn probe() {let mut x=1; let held=&mut x;
        {let mut y=2; let held=&mut y; let n=*held;};
        let alias=&mut x; *held; }";
    check(&source.replace("let alias=&mut x;", ""), None);
    check(source, Some(("let held=&mut x", true)));
}

#[test]
fn the_outer_field_still_excludes_its_parent_and_allows_its_sibling() {
    let head = "type Pair is {left:Int, right:Int};
        fn probe() { let mut x=Pair{left:1,right:2}; let held=&mut x.left;
        {let mut x=Pair{left:3,right:4}; let fresh=&mut x.left; *fresh;};";
    for (place, conflict) in [("x.right", false), ("x.left", true), ("x", true)] {
        check(
            &format!("{head} let alias=&mut {place}; *held; }}"),
            conflict.then_some(("let held=&mut x.left", true)),
        );
    }
}

#[test]
fn writes_calls_and_retained_fields_observe_the_same_lexical_boundary() {
    for inner in ["x=3;", "receive(&mut x);"] {
        let head = format!(
            "fn receive(a:&mut Int) {{ *a=2; }}
            fn probe() {{let mut x=1; let held=&mut x; {{let mut x=2; {inner} }};"
        );
        check(&format!("{head} *held; }}"), None);
        check(
            &format!("{head} {inner} *held; }}"),
            Some(("let held=&mut x", true)),
        );
    }
    let head = "type Guard is {address:&mut Int};
        fn probe() {let mut x=1; let guard=Guard{address:&mut x};
        { let mut x=2; let alias=&mut x; *alias; };";
    check(&format!("{head} *guard.address; }}"), None);
    check(
        &format!("{head} let alias=&mut x; *guard.address; }}"),
        Some(("address:&mut x", true)),
    );
}

#[test]
fn a_shadowed_local_does_not_acquire_the_outer_lifetime() {
    let source = "fn probe(input:&Int)->&Int { let mut x=3; let held=&mut x;
        { let mut x=2; return &x; } input }";
    inspect(source, |errors| {
        let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(var.as_str(), "x");
        assert_eq!(ref_span.start as usize, source.find("&x;").unwrap());
    });
}
