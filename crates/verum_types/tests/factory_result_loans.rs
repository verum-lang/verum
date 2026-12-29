//! A factory can return a record containing live exclusive references (T6705).
use verum_common::List;
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, TypeError};

#[track_caller]
fn inspect(source: &str, check: impl FnOnce(&[&TypeError])) {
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
    let found: List<_> = errors.iter().chain(checker.diagnostic_sources()).collect();
    check(found.as_slice());
}

#[track_caller]
fn accepts(source: &str) {
    inspect(source, |errors| {
        assert!(errors.is_empty(), "{source}: {errors:?}")
    });
}

#[track_caller]
fn conflict(source: &str, first: &str, second: &str) {
    inspect(source, |errors| {
        let [
            TypeError::BorrowConflict {
                var,
                existing_is_mut: true,
                existing_borrow_span,
                new_borrow_span,
                new_is_mut,
            },
        ] = errors
        else {
            panic!("{source}: {errors:?}");
        };
        assert_eq!(var.as_str(), "buf", "{source}");
        let start = source.find(first).unwrap() as u32;
        let next = source.rfind(second).unwrap() as u32;
        assert_eq!(existing_borrow_span.start, start, "{source}");
        assert_eq!(
            existing_borrow_span.end,
            start + first.len() as u32,
            "{source}"
        );
        // Mutable access checks the addressed place before forming its loan.
        assert!(
            new_borrow_span.start >= next && new_borrow_span.end <= next + second.len() as u32,
            "{source}"
        );
        assert_eq!(*new_is_mut, second.starts_with("&mut"), "{source}");
    });
}

const WRITER: &str = "
    type Writer is { target: &mut Int, offset: Int };
    implement Writer {
        fn at(target: &mut Int, offset: Int) -> Writer { Writer { target, offset } }
        fn put(&mut self, input: &Int) { *self.target = *input + self.offset; }
    }
    fn build(target: &mut Int) -> Writer { Writer { target, offset: 0 } }
    fn pass<T>(x: T) -> T { x }
    fn consume(x: Writer) -> Int { *x.target }
    fn combine(input: &Int, x: Writer) -> Int { *x.target + *input }
    fn probe() { let mut buf = 1; let other = 2;";

#[test]
fn bound_and_temporary_receivers_exclude_aliases() {
    for factory in [
        "Writer.at(&mut buf, 4)",
        "build(&mut buf)",
        "pass(Writer.at(&mut buf, 4))",
        "pass(pass(build(&mut buf)))",
    ] {
        for invocation in [
            format!("let mut writer = {factory}; writer.put"),
            format!("{factory}.put"),
        ] {
            accepts(&format!("{WRITER} {invocation}(&other); }}"));
            conflict(
                &format!("{WRITER} {invocation}(&buf); }}"),
                "&mut buf",
                "&buf",
            );
        }
        let head = format!("{WRITER} let writer = {factory};");
        for alias in ["&buf", "&mut buf"] {
            conflict(
                &format!("{head} let bad = {alias}; *writer.target; }}"),
                "&mut buf",
                alias,
            );
        }
    }
}

#[test]
fn an_owned_forward_preserves_the_original_acquisition() {
    for transfer in ["writer", "pass(writer)"] {
        let head = format!("{WRITER} let writer = build(&mut buf); let mut next = {transfer};");
        accepts(&format!("{head} next.put(&other); }}"));
        conflict(&format!("{head} next.put(&buf); }}"), "&mut buf", "&buf");
    }
}

#[test]
fn generic_fields_use_the_selected_reference_mode() {
    let head = "type Item<T> is { value: T };
        fn store<T>(x: T) -> Item<T> { Item { value: x } }
        fn probe() { let mut buf = 1;";
    for mode in ["&mut", "&checked mut"] {
        let address = format!("{mode} buf");
        let source = format!("{head} let item = store({address});");
        accepts(&format!("{source} *item.value; }}"));
        conflict(
            &format!("{source} let other = &buf; *item.value; }}"),
            &address,
            "&buf",
        );
    }
    accepts(&format!(
        "{head} let item = store(&buf); let other = &buf; *item.value; }}"
    ));
    accepts(&format!(
        "{head} let item = store(7); let other = &mut buf; item.value; }}"
    ));
}

#[test]
fn a_named_parent_is_reborrowed_for_the_factorys_region() {
    let source = format!("{WRITER} let handle = &mut buf; {{ let mut writer = build(handle);");
    accepts(&format!("{source} writer.put(&other); }}; *handle = 3; }}"));
    let invalid = format!("{source} *handle = 3; writer.put(&other); }}; }}");
    inspect(&invalid, |errors| {
        assert!(
            errors
                .iter()
                .any(|error| matches!(error, TypeError::BorrowConflict {
            var, existing_is_mut: true, new_is_mut: true, ..
        } if var.as_str() == "handle")),
            "{invalid}: {errors:?}"
        );
    });
}

#[test]
fn shadowing_does_not_merge_distinct_storage_slots() {
    accepts(&format!(
        "{WRITER} let mut writer = build(&mut buf);
        {{ let buf = 4; writer.put(&buf); }}; }}"
    ));
}

#[test]
fn previous_arguments_and_implicit_reads_overlap_an_exclusive_payload() {
    accepts(&format!("{WRITER} combine(&other, build(&mut buf)); }}"));
    let source = format!("{WRITER} combine(&buf, build(&mut buf)); }}");
    inspect(&source, |errors| {
        assert!(
            matches!(errors, [TypeError::BorrowConflict {
            var, existing_is_mut: false, new_is_mut: true, existing_borrow_span, new_borrow_span,
        }] if var.as_str() == "buf"
            && existing_borrow_span.start as usize == source.rfind("&buf").unwrap()
            && new_borrow_span.start as usize == source.rfind("&mut buf").unwrap()),
            "{source}: {errors:?}"
        );
    });
    for invocation in ["build(&mut buf).put", "let mut x = build(&mut buf); x.put"] {
        accepts(&format!("{WRITER} {invocation}(other); }}"));
        conflict(
            &format!("{WRITER} {invocation}(buf); }}"),
            "&mut buf",
            "buf",
        );
    }
}

#[test]
fn scalar_results_and_scope_end_release_temporary_loans() {
    for statement in [
        "Writer.at(&mut buf, 4).put(&other);",
        "let answer = consume(build(&mut buf));",
        "{ let mut writer = build(&mut buf); writer.put(&other); };",
    ] {
        accepts(&format!(
            "{WRITER} {statement} let later = &mut buf; *later = 3; }}"
        ));
    }
}

#[test]
fn mixed_permissions_keep_disjoint_fields_and_shared_inputs_separate() {
    let head = "type Pair is { left: Int, right: Int };
        type Binding<T> is { data: &mut T, tag: &T };
        fn link<T>(tag: &T, data: &mut T) -> Binding<T> { Binding { data, tag } }
        fn probe() { let mut buf = Pair { left: 1, right: 2 }; let tag = 4;
        let item = link(&tag, &mut buf.left);";
    accepts(&format!(
        "{head} let other = &mut buf.right; let again = &tag; *item.data; }}"
    ));
    for alias in ["&buf", "&buf.left", "&mut buf.left"] {
        conflict(
            &format!("{head} let other = {alias}; *item.data; }}"),
            "&mut buf.left",
            alias,
        );
    }
}

#[test]
fn shared_fields_do_not_inherit_a_mutable_receivers_permission() {
    let head = "type Reader<T> is { data: &T };
        implement<T> Reader<T> { fn read(&mut self, x: &T) -> Int { 4 } }
        fn open<T>(data: &T) -> Reader<T> { Reader { data } }
        fn probe() { let mut buf = 1;";
    accepts(&format!("{head} let mut r = open(&buf); r.read(&buf); }}"));
    accepts(&format!("{head} open(&buf).read(&buf); }}"));
}

#[test]
fn erroneous_operands_still_report_a_type_error() {
    let source = format!("{WRITER} let writer = Writer.at(&mut buf, false); }}");
    inspect(&source, |errors| {
        assert!(
            errors
                .iter()
                .any(|error| matches!(error, TypeError::Mismatch { .. })),
            "{source}: {errors:?}"
        )
    });
}

#[test]
fn replacing_a_generic_payload_does_not_reborrow_its_slot() {
    // core.base.memory.replace, used to empty an owned slot before polling it again.
    let head = r#"
        type Pending<T> is Empty | Ready(T);
        fn replace<T>(dest: &mut T, src: T) -> T { @intrinsic("replace", dest, src) }
        fn discard<T>(value: T) {}
        fn poll<T>(slot: &mut Pending<T>) {}
        fn step<T>(slot: &mut Pending<T>, next: Pending<T>) {
    "#;
    for exchange in [
        "replace(slot, next)",
        r#"@intrinsic("replace", slot, next)"#,
    ] {
        accepts(&format!(
            "{head} let old: Pending<T> = {exchange}; discard(old); poll(slot); }}"
        ));
    }
}

#[test]
fn generic_aggregate_results_do_not_authorize_an_exclusive_loan() {
    // As in List.splice, the record contains T but does not borrow its owner.
    accepts(
        r#"
        type Store<T> is { item: T };
        fn replace<T>(dest: &mut T, src: T) -> T { @intrinsic("replace", dest, src) }
        implement<T> Store<T> {
            fn swap_out(&mut self, next: Store<T>) -> Store<T> {
                let old = replace(self, next);
                old
            }
        }
        "#,
    );
}

#[test]
fn a_qualified_unit_call_preserves_its_output_argument() {
    // A codec forwards its caller's output handle to a module-level append helper.
    accepts(
        "module codec {
            public fn encode_into(input: &Int, out: &mut Int) { *out = *input; }
        }
        fn encode(input: &Int, out: &mut Int) {
            codec.encode_into(input, out);
            cog.codec.encode_into(input, out)
        }",
    );
}

#[test]
fn a_module_factory_completes_its_loan_once() {
    let head = "mount tools.{Writer};
        module tools {
            public type Writer is { public target: &mut Int };
            public fn make(target: &mut Int) -> Writer { Writer { target } }
        }
        fn probe() { let mut buf = 1; let other = 2;";
    for path in ["tools.make", "cog.tools.make"] {
        let call = format!("{head} let writer = {path}(&mut buf);");
        accepts(&format!("{call} let read = &other; *writer.target; }}"));
        conflict(
            &format!("{call} let read = &buf; *writer.target; }}"),
            "&mut buf",
            "&buf",
        );
    }
}
