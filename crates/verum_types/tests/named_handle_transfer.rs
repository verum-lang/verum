//! A record field receives the handle and keeps the original exclusive loan.
use verum_ast::FileId;
use verum_common::List;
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

fn accepts(source: &str) {
    inspect(source, |errors| {
        assert!(errors.is_empty(), "{source}: {errors:?}")
    });
}

fn moved(source: &str, transfer: &str, reuse: &str) {
    inspect(source, |errors| {
        let [
            TypeError::MovedValueUsed {
                name,
                moved_at,
                used_at,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(name.as_str(), "a");
        let at = source.find(transfer).unwrap() + transfer.rfind('a').unwrap();
        let used = source.rfind(reuse).unwrap() + reuse.rfind('a').unwrap();
        assert_eq!(
            (moved_at.start as usize, moved_at.end as usize),
            (at, at + 1),
            "{source}"
        );
        assert_eq!(
            (used_at.start as usize, used_at.end as usize),
            (used, used + 1),
            "{source}"
        );
    });
}

const HEAD: &str = "type Ref is { value: &mut Int };";
const LOCAL: &str = "let mut n=1; let a=&mut n;";
const STORE: &str = "let item=Ref { value:a };";

#[test]
fn ordinary_uses_borrow_and_one_transfer_can_be_destructured() {
    let source = format!(
        "{HEAD} fn observe(x:&mut Int) {{ *x=3; }}
        fn probe() {{ {LOCAL} *a=2; *a; observe(a); *a; {STORE}
        match item {{ Ref {{ value:h }} => {{ *h; }}, }}; }}"
    );
    accepts(&source);
    accepts(&source.replace("&mut", "&checked mut"));
    accepts(&format!(
        "{HEAD} fn probe(a:&mut Int) {{ {STORE} *item.value; }}"
    ));
    accepts(
        &format!("{HEAD} fn probe() {{ {LOCAL} {STORE} *a; *item.value; }}").replace("&mut", "&"),
    );
}

#[test]
fn a_rename_passes_on_the_exact_loan_even_with_shadowing() {
    for next in ["a", "other"] {
        accepts(&format!(
            "{HEAD} fn probe() {{ {LOCAL} let {next}=a;
            let item:Ref=Ref {{value:({next})}}; *item.value; }}"
        ));
    }
    accepts(&format!(
        "{HEAD} fn probe() {{ {LOCAL}
        {{ let mut n=2; let a=&mut n; {STORE} *item.value; }}; *a; }}"
    ));
    let source = format!("{HEAD} fn probe() {{ {LOCAL} let b=a; {STORE} }}");
    moved(&source, "let b=a", "value:a");
}

#[test]
fn an_old_holder_cannot_read_write_or_transfer_again() {
    for use_site in ["*a", "*a=4", "let next=Ref { value:a }", "observe(a)"] {
        let source = format!(
            "{HEAD} fn observe(x:&mut Int) {{ *x=3; }}
            fn probe() {{ {LOCAL} {STORE} {use_site}; }}"
        );
        moved(&source, "value:a", use_site);
    }
    let source = format!("{HEAD} fn probe(a:&mut Int) {{ {STORE} *a; }}");
    moved(&source, "value:a", "*a");
    let source =
        format!("{HEAD} fn probe() {{ {LOCAL} {STORE} *a; }}").replace("&mut", "&checked mut");
    moved(&source, "value:a", "*a");
    let source =
        format!("type Ref is {{ a:&mut Int }}; fn probe() {{ {LOCAL} let item=Ref {{ a }}; *a; }}");
    moved(&source, "Ref { a", "*a");
}

#[test]
fn distinct_fields_need_distinct_handles() {
    let head = "type Pair is { one:&mut Int, two:&mut Int };";
    accepts(&format!(
        "{head} fn probe() {{ {LOCAL} let mut m=2; let b=&mut m;
        let both=Pair {{ one:a, two:b }}; *both.one; *both.two; }}"
    ));
    for (input, init) in [("", LOCAL), ("a:&mut Int", "")] {
        let source =
            format!("{head} fn probe({input}) {{ {init} let both=Pair {{ one:a, two:a }}; }}");
        moved(&source, "one:a", "two:a");
    }
}

#[test]
fn matching_a_stored_handle_does_not_end_the_original_loan() {
    let head = format!(
        "{HEAD} type Two is {{ x:Int, y:Int }};
        fn probe() {{ let mut n=Two {{x:1,y:2}}; let a=&mut n.x; {STORE}
        match item {{ Ref {{ value:h }} => {{ *h; }}, }};"
    );
    accepts(&format!("{head} let fresh=&mut n.y; *fresh; }}"));
    for alias in ["&mut n.x", "&mut n", "&n.x"] {
        let source = format!("{head} let conflict={alias}; }}");
        inspect(&source, |errors| {
            let [
                TypeError::BorrowConflict {
                    var,
                    existing_borrow_span,
                    existing_is_mut: true,
                    new_borrow_span,
                    new_is_mut,
                },
            ] = errors
            else {
                panic!("{source}: {errors:?}")
            };
            assert_eq!(var.as_str(), "n");
            assert_eq!(
                existing_borrow_span.start as usize,
                source.find("&mut n.x").unwrap()
            );
            assert_eq!(*new_is_mut, alias.starts_with("&mut"));
            assert!(new_borrow_span.start as usize >= source.rfind(alias).unwrap());
        });
    }
}

#[test]
fn a_moved_loan_still_cannot_escape_a_local() {
    let source = format!("{HEAD} fn probe()->Ref {{ {LOCAL} {STORE} item }}");
    inspect(&source, |errors| {
        let [TypeError::DanglingReference { var, ref_span, .. }] = errors else {
            panic!("{source}: {errors:?}")
        };
        assert_eq!(var.as_str(), "n");
        assert_eq!(ref_span.start as usize, source.rfind("item").unwrap());
    });
}
