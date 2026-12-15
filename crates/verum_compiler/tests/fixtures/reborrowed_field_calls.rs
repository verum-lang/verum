use super::*;

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Step<T> is Pending | Ready(T);
    public type Scratch is { public n: Int };
    public type Work is protocol {
        fn read(&mut self, scratch: &mut Scratch) -> Step<&Int>;
    };
    public type Driver is protocol {
        fn poll_first(&mut self) -> Step<&Int>;
        fn finish(mut self) -> Step<&Int> { self.poll_first() }
    };
    public type Frame<S> is { public external: &mut S, public scratch: Scratch };
    implement<S: Work> Driver for Frame<S> {
        fn poll_first(&mut self) -> Step<&Int> { (*self.external).read(&mut self.scratch) }
    }
"#;

const IMPORTS: &str =
    "module archive.client; mount archive.equalities.{Step, Scratch, Work, Driver, Frame};";
const VALUE: &str = r#"
    type Value is { n:&Int };
    implement Work for Value {
        fn read(&mut self, scratch:&mut Scratch) -> Step<&Int> { Step.Ready(self.n) }
    }
    fn integer(source: &mut Value) -> Int {
        let frame = Frame { external: source, scratch: Scratch { n: 1 } };
        match frame.finish() { Step.Ready(n) => *n, Step.Pending => 0 }
    }
"#;
const EXTERNAL: &str = r#"
    type Stored is { n: &Int };
    implement Work for Stored {
        fn read(&mut self, scratch:&mut Scratch) -> Step<&Int> { Step.Ready(self.n) }
    }
    fn retained(source: &mut Stored) -> &Int {
        let frame = Frame { external: source, scratch: Scratch { n: 1 } };
        match frame.finish() { Step.Ready(n) => n, Step.Pending => panic("pending") }
    }
"#;
const RETURN_SCRATCH: &str = r#"
    type Leaks is {};
    implement Work for Leaks {
        fn read(&mut self, scratch:&mut Scratch) -> Step<&Int> { Step.Ready(&scratch.n) }
    }
    fn exposed(source: &mut Leaks) -> &Int {
        let frame = Frame { external: source, scratch: Scratch { n: 1 } };
        match frame.finish() { Step.Ready(n) => n, Step.Pending => panic("pending") }
    }
"#;
const RETAIN_SCRATCH: &str = r#"
    type Writes is { n: &Scratch };
    implement Work for Writes {
        fn read(&mut self, scratch: &mut Scratch) -> Step<&Int> {
            self.n = scratch;
            Step.Pending
        }
    }
    fn alter(source: &mut Writes) {
        let frame = Frame { external: source, scratch: Scratch { n: 1 } };
        let result = frame.finish();
    }
"#;
const SHORT: &str = r#"
    fn leave() -> &Int {
        let number = 99;
        let mut local = Stored { n: &number };
        retained(&mut local)
    }
"#;
const INLINE: &str = r#"
    type Inline is { n: Int };
    implement Work for Inline {
        fn read(&mut self, scratch:&mut Scratch) -> Step<&Int> { Step.Ready(&self.n) }
    }
    fn escape(source: &mut Inline) -> &Int {
        let frame = Frame { external: source, scratch: Scratch { n: 1 } };
        match frame.finish() { Step.Ready(n) => n, Step.Pending => panic("pending") }
    }
"#;

#[test]
fn reborrowed_field_calls_follow_the_selected_receiver_after_independent_import() {
    use verum_ast::source_signature::{
        ForwardedReceiver, capture_source_signature, checked_forwarded_borrowed_call,
        set_checked_forwarded_borrowed_call, validate_source_signature,
    };
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let errors = errors(&mut checker, PROVIDER);
    assert!(
        errors.is_empty() && checker.diagnostics().iter().all(|d| !d.is_error()),
        "provider: {errors:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let method = ast
        .items
        .iter()
        .find_map(|item| {
            let verum_ast::ItemKind::Impl(block) = &item.kind else {
                return None;
            };
            block.items.iter().find_map(|member| match &member.kind {
                verum_ast::decl::ImplItemKind::Function(function)
                    if function.name.as_str() == "poll_first" =>
                {
                    Some(function)
                }
                _ => None,
            })
        })
        .unwrap();
    let (forwarder, projection) = checked_forwarded_borrowed_call(method).unwrap();
    assert_eq!(projection, ForwardedReceiver::DereferencedField);
    assert_eq!(forwarder.receiver_field.as_str(), "external");
    assert_eq!(forwarder.protocol.as_str(), "archive.equalities.Work");
    assert_eq!(forwarder.member.as_str(), "read");
    assert_eq!(forwarder.arguments.len(), 1);
    assert_eq!(forwarder.arguments[0].field.as_str(), "scratch");
    assert!(forwarder.mutable_receiver && forwarder.arguments[0].mutable);
    let mut overlap = capture_source_signature(method, true).unwrap();
    let mut bad = forwarder.clone();
    bad.arguments[0].field = bad.receiver_field.clone();
    set_checked_forwarded_borrowed_call(&mut overlap, bad, projection);
    assert!(validate_source_signature(&overlap, true).is_err());
    let seq = [
        (VALUE, true),
        (EXTERNAL, true),
        (RETURN_SCRATCH, false),
        (RETAIN_SCRATCH, false),
        (INLINE, false),
    ];
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let image = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .unwrap();
        let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        let prior = before_consuming_receiver_borrows(&image);
        for mut bytes in [
            verum_vbc::serialize::serialize_module(&prior).unwrap(),
            verum_vbc::serialize::serialize_archive_member(&prior).unwrap(),
        ] {
            bytes[6..8].copy_from_slice(
                &(verum_vbc::format::REBORROWED_FIELD_CALL_VERSION - 1).to_le_bytes(),
            );
            let err = verum_vbc::deserialize::deserialize_module(&bytes).unwrap_err();
            assert!(err.to_string().contains("2.116"), "{err}");
        }
        let short = format!("{EXTERNAL} {SHORT}");
        for eager in [false, true] {
            for (client, allowed) in seq
                .iter()
                .copied()
                .chain(std::iter::once((short.as_str(), false)))
            {
                let failures = consumer_errors(&metadata, &format!("{IMPORTS} {client}"), eager);
                if allowed {
                    assert!(
                        failures.is_empty(),
                        "interface={interface} eager={eager}\n{client}\n{failures:#?}"
                    );
                } else {
                    assert!(
                        !failures.is_empty() && failures.iter().all(|e| e.starts_with("E312 ")),
                        "interface={interface} eager={eager}\n{client}\n{failures:#?}"
                    );
                }
            }
        }
        if !interface {
            let client = format!(
                r#"{IMPORTS} {VALUE} {EXTERNAL}
                fn main() -> Int {{
                    let second = 32;
                    let first = 41; let mut a = Value {{ n: &first }};
                    let mut b = Stored {{ n: &second }};
                    integer(&mut a) + *retained(&mut b)
                }}"#
            );
            execute_imported_program(&client, &metadata, &decoded);
        }
    }
}

#[test]
fn a_forwarded_owned_number_checks_writes_to_the_external_receiver() {
    let source = PROVIDER.replace("Step<&Int>", "Step<Int>");
    let mut ast = parse(&source);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path(OWNER);
    checker.register_primitives();
    let failures = errors(&mut checker, &source);
    assert!(
        failures.is_empty() && checker.diagnostics().iter().all(|d| !d.is_error()),
        "provider: {failures:?} {:?}",
        checker.diagnostics()
    );
    checker.commit_resolved_call_targets(&mut ast);
    let owned = r#"
        type Number is { n:Int };
        implement Work for Number {
            fn read(&mut self, scratch:&mut Scratch) -> Step<Int> { Step.Ready(self.n) }
        }
        fn next(source: &mut Number) -> Int {
            let frame = Frame { external: source, scratch: Scratch { n: 1 } };
            match frame.finish() { Step.Ready(n) => n, Step.Pending => 0 }
        }
        fn main() -> Int {
            let mut first = Number { n: 41 };
            let mut second = Number { n: 32 };
            next(&mut first) + next(&mut second)
        }
    "#;
    let observing =
        |call: &str| owned.replace("Step.Ready(self.n)", &format!("{call}; Step.Ready(self.n)"));
    let printed = observing(r#"print("entered")"#);
    let callback = r#"
    type Subscriber is { sink: fn(Text) -> () };
    implement Work for Subscriber {
        fn read(&mut self, scratch: &mut Scratch) -> Step<Int> {
            (self.sink)("entered");
            Step.Ready(1)
        }
    }
    fn forward(input: &mut Subscriber) -> Int {
        let frame = Frame { external: input, scratch: Scratch { n: 1 } };
        match frame.finish() { Step.Ready(n) => n, Step.Pending => 0 }
    }
    "#;
    let cases = [
        (printed.clone(), true),
        (
            callback.replace(r#"(self.sink)("entered")"#, r#"println("entered")"#),
            true,
        ),
        (callback.to_owned(), false),
        (observing("println(self.n)"), true),
        (format!("fn print<T>(input: T) {{}} {printed}"), false),
        (
            format!(
                "fn opaque<T>(input: T) {{}} {}",
                observing(r#"opaque("entered")"#)
            ),
            false,
        ),
        (observing("print(scratch)"), false),
        (
            RETAIN_SCRATCH.replace("Step<&Int>", "Step<Int>").replace(
                "self.n = scratch;",
                r#"print("entered"); self.n = scratch;"#,
            ),
            false,
        ),
    ];
    let check = |client: &str, allowed: bool, failures: &List<Text>| {
        if allowed {
            assert!(failures.is_empty(), "{client}\n{failures:?}");
        } else {
            assert!(
                !failures.is_empty()
                    && failures
                        .iter()
                        .all(|issue| issue.starts_with("E312 ") && issue.contains(".finish")),
                "{client}\n{failures:?}"
            );
        }
    };
    for (client, allowed) in &cases {
        let mut local = TypeChecker::with_minimal_context();
        local.set_current_module_path(OWNER);
        local.register_builtins();
        check(
            client,
            *allowed,
            &errors(&mut local, &format!("{source} {client}")),
        );
    }
    for interface in [true, false] {
        let mut generator = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let image = if interface {
            generator.collect_declaration_interface(&[&ast])
        } else {
            generator.compile_module(&ast)
        }
        .unwrap();
        let wire = verum_vbc::serialize::serialize_module(&image).unwrap();
        let mut previous_minor = wire.clone();
        previous_minor[6..8].copy_from_slice(
            &(verum_vbc::format::CONSUMED_RECEIVER_BORROWS_VERSION - 1).to_le_bytes(),
        );
        let error = verum_vbc::deserialize::deserialize_module_validated(&previous_minor).unwrap_err();
        assert!(error.to_string().contains("2.117"), "{error}");
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish(&decoded).unwrap();
        for eager in [false, true] {
            for (client, allowed) in &cases {
                let issues = consumer_errors_with(
                    OWNER,
                    &metadata,
                    &format!("{IMPORTS} {client}"),
                    eager,
                    TypeChecker::register_builtins,
                );
                check(client, *allowed, &issues);
            }
            let success = consumer_errors(&metadata, &format!("{IMPORTS} {owned}"), eager);
            assert!(success.is_empty(), "{success:?}");
            let writes = RETAIN_SCRATCH.replace("Step<&Int>", "Step<Int>");
            let failures = consumer_errors(&metadata, &format!("{IMPORTS} {writes}"), eager);
            assert!(failures.iter().any(|issue| issue.starts_with("E312")), "{failures:?}");
        }
        if !interface {
            execute_imported_program(
                &format!("{IMPORTS} {owned}"),
                &metadata,
                &decoded,
            );
        }
    }
}
