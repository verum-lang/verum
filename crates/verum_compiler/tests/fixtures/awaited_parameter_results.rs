use super::{consumer_errors_in, errors, parse, publish_in};
use verum_ast::ItemKind;
use verum_ast::source_signature::{checked_borrowed_parameter_results, has_checked_parameter_await};
use verum_ast::ty::ReceiverResultCondition;
use verum_types::TypeChecker;
use verum_vbc::codegen::{CodegenConfig, VbcCodegen};

const FUTURES: &str = "core.async.future";
const DECLARATIONS: &str = r#"
    module core.async.future;
    public type Waker is { public number: Int };
    public type Context is { public number: Int, public waker: &Waker };
    implement Context {
        public fn from_waker(waker: &Waker) -> Context { Context { number: 17, waker } }
    }
    public fn noop_waker() -> Waker { Waker { number: 1 } }
    public type Thread is ();
    implement Thread { public fn yield_now() {} }
    public type Poll<T> is Pending | Ready(T);
    public type Future is protocol {
        type Output;
        fn poll(&mut self, clock: &mut Context) -> Poll<Self.Output>;
    };
    public type Named is protocol { fn name(&self) -> Int; };
    public fn unrelated<F: Named>(value: F) -> Int { value.name() }
    public async fn finish<F: Future>(job: F) -> F.Output { job.await }
    public async fn finish_factory<F: Future>(factory: fn() -> F) -> F.Output {
        let job = factory();
        job.await
    }
    public async fn relay<G: Future>(job: G) -> G.Output { finish(job) }
    public async fn choose<F: Future>(job: F, fallback: F.Output) -> F.Output { fallback }
    public async fn inspect<F: Future<Output=&Int>>(job: F) -> Int { *job.await }
    public type Gate is { public tag: Int };
    implement Gate {
        public async fn complete<F: Future>(self, job: F) -> F.Output { job.await }
        public async fn fallback<F: Future>(self, job: F, result: F.Output) -> F.Output { result }
    }
"#;

#[test]
fn a_wholly_checked_await_requires_the_selected_poll_after_import() {
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(FUTURES);
    let failures = errors(&mut checker, DECLARATIONS);
    assert!(failures.is_empty(), "{failures:?}");
    let mut ast = parse(DECLARATIONS);
    checker.commit_resolved_call_targets(&mut ast);
    let poll = ReceiverResultCondition { parameter: 0, protocol: "core.async.future.Future".into(), method: "poll".into() };
    for item in &ast.items {
        if let ItemKind::Function(function) = &item.kind {
            match function.name.as_str() {
                "finish" | "finish_factory" | "relay" | "inspect" => {
                    assert!(has_checked_parameter_await(function));
                    assert_eq!(checked_borrowed_parameter_results(function), Some(std::slice::from_ref(&poll)));
                }
                "choose" => {
                    assert!(has_checked_parameter_await(function));
                    assert_eq!(checked_borrowed_parameter_results(function), Some([].as_slice()));
                }
                "unrelated" => assert!(!has_checked_parameter_await(function)),
                _ => {}
            }
        }
    }
    for interface in [true, false] {
        let mut producer = VbcCodegen::with_config(CodegenConfig::new(FUTURES));
        let module = if interface { producer.collect_declaration_interface(&[&ast]) } else { producer.compile_module(&ast) }.unwrap();
        let mut wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish_in(FUTURES, &reopened).unwrap();
        let mut stale = verum_types::core_metadata::encode_metadata(&metadata).unwrap();
        stale[8..12].copy_from_slice(&23_u32.to_le_bytes());
        let error = verum_types::core_metadata::decode_metadata(&stale).unwrap_err();
        assert!(error.contains("unsupported metadata schema"), "{error}");
        let prior = super::before_consuming_receiver_borrows(&module);
        wire = verum_vbc::serialize::serialize_module(&prior).unwrap();
        let previous_factory = verum_vbc::format::AWAITED_FACTORY_RESULTS_VERSION - 1;
        wire[6..8].copy_from_slice(&previous_factory.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&wire).unwrap_err().to_string().contains("awaited factory"));
        let previous = verum_vbc::format::AWAITED_PARAMETER_RESULTS_VERSION - 1;
        wire[6..8].copy_from_slice(&previous.to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&wire).unwrap_err().to_string().contains("awaited"));
        for eager in [false, true] {
            for (output, ready, caller, fallback, external) in [
                ("Int", "self.number", "x: &Int", "11", true),
                ("&Int", "self.prior", "x: &Int", "x", true),
                ("&Int", "&self.number", "x: &Int", "x", false),
                ("&Int", "&clock.number", "x: &Int", "x", false),
            ] {
                let worker = format!(r#"
                    mount core.async.future.{{Poll, Context, Future, Gate, finish, finish_factory, relay, choose, inspect}};
                    type Work is {{ number: Int, prior: &Int }};
                    implement Future for Work {{
                        type Output = {output};
                        fn poll(&mut self, clock: &mut Context) -> Poll<{output}> {{ Poll.Ready({ready}) }}
                    }}
                "#);
                let job = "Work { number: 73, prior: x }";
                let calls = [
                    (format!("finish({job})"), output, external),
                    (format!("finish_factory(|| {job})"), output, external),
                    (format!("relay({job})"), output, external),
                    (format!("Gate {{ tag: 0 }}.complete({job})"), output, external),
                    (format!("let complete = Gate {{ tag: 0 }}.complete; complete({job})"), output, external),
                    (format!("choose({job}, {fallback})"), output, true),
                    (format!("Gate {{ tag: 0 }}.fallback({job}, {fallback})"), output, true),
                ];
                for (call, result, allowed) in calls {
                    let client = format!("{worker} async fn run({caller}) -> {result} {{ {call} }}");
                    let diagnostics = consumer_errors_in(FUTURES, &metadata, &client, eager);
                    if allowed {
                        assert!(diagnostics.is_empty(), "{interface}/{eager} {call}: {diagnostics:?}");
                    } else {
                        assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.starts_with("E312 ")), "{interface}/{eager} {call}: {diagnostics:?}");
                    }
                }
                if output == "&Int" {
                    let inspect = format!("{worker} async fn run({caller}) -> Int {{ inspect({job}) }}");
                    let diagnostics = consumer_errors_in(FUTURES, &metadata, &inspect, eager);
                    if external { assert!(diagnostics.is_empty(), "{diagnostics:?}"); }
                    else { assert!(diagnostics.iter().any(|d| d.starts_with("E312 ")), "{diagnostics:?}"); }
                }
            }
            for chooser in ["finish(Work { prior: &n })", "choose(Work { prior: &n }, &n)", "Gate {tag:0}.complete(Work {prior:&n})"] {
                let client = format!(r#"
                    mount core.async.future.{{Poll, Context, Future, Gate, finish, choose}};
                    type Work is {{ prior: &Int }};
                    implement Future for Work {{ type Output = &Int;
                        fn poll(&mut self, c: &mut Context) -> Poll<&Int> {{ Poll.Ready(self.prior) }}
                    }}
                    async fn escape() -> &Int {{ let n=7; {chooser} }}
                "#);
                let diagnostics = consumer_errors_in(FUTURES, &metadata, &client, eager);
                assert!(diagnostics.iter().any(|d| d.starts_with("E312 ")), "{interface}/{eager} {chooser}: {diagnostics:?}");
            }
        }
    }
}

#[test]
fn a_consumer_selects_the_poll_of_a_composed_future() {
    let source = format!(r#"{DECLARATIONS}
        public type Envelope<F> is {{ public work: F, public previous: &Int, public n: Int }};
        implement<F: Future> Future for Envelope<F> {{
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {{ Poll.Pending }}
        }}
        public async fn enclosed<F: Future>(input: F, prior: &Int) -> &Int {{
            Envelope {{ work: input, previous: prior, n: 17 }}.await
        }}
        public async fn relay_enclosed<F: Future>(input: F, prior: &Int) -> &Int {{ enclosed(input, prior) }}
        implement Gate {{
            public async fn enclosed<F: Future>(self, input: F, prior: &Int) -> &Int {{
                Envelope {{ work: input, previous: prior, n: self.tag }}.await
            }}
        }}
    "#);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(FUTURES);
    let failures = errors(&mut checker, &source);
    assert!(failures.is_empty(), "{failures:?}");
    let mut ast = parse(&source);
    checker.commit_resolved_call_targets(&mut ast);
    for item in &ast.items {
        if let ItemKind::Function(function) = &item.kind
            && matches!(function.name.as_str(), "enclosed" | "relay_enclosed")
        {
            let conditions = verum_ast::source_signature::awaited_applications(function);
            assert_eq!(conditions.len(), 1, "{}", function.name);
            assert_eq!(conditions[0].method.as_str(), "poll");
        }
    }
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(FUTURES));
        let module = if interface { codegen.collect_declaration_interface(&[&ast]) } else { codegen.compile_module(&ast) }.unwrap();
        let wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let metadata = publish_in(FUTURES, &verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap()).unwrap();
        for eager in [false, true] {
            for (result, accepted) in [("self.previous", true), ("&self.n", false)] {
                let worker = format!(r#"
                    mount core.async.future.{{Context, Poll, Future, Gate, Envelope, enclosed, relay_enclosed}};
                    type Work is {{ n: Int }};
                    implement Future for Work {{ type Output = Int;
                        fn poll(&mut self, clock: &mut Context) -> Poll<Int> {{ Poll.Ready(self.n) }}
                    }}
                    @specialize implement Future for core.async.future.Envelope<Work> {{ type Output = &Int;
                        fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {{ Poll.Ready({result}) }}
                    }}
                "#);
                for call in ["enclosed(Work {n: 1}, x)", "relay_enclosed(Work {n: 2}, x)",
                    "Gate {tag: 3}.enclosed(Work {n: 3}, x)", "let done = Gate {tag: 4}.enclosed; done(Work {n: 4}, x)"]
                {
                    let program = format!("{worker} async fn run(x: &Int) -> &Int {{ {call} }}");
                    let failures = consumer_errors_in(FUTURES, &metadata, &program, eager);
                    if accepted { assert!(failures.is_empty(), "{interface}/{eager} {call}: {failures:?}"); }
                    else { assert!(!failures.is_empty() && failures.iter().all(|d| d.starts_with("E312 ")), "{interface}/{eager} {call}: {failures:?}"); }
                }
                let local = format!("{worker} async fn leak() -> &Int {{ let n=7; let done=Gate {{tag:4}}.enclosed; done(Work {{n:4}}, &n) }}");
                let failures = consumer_errors_in(FUTURES, &metadata, &local, eager);
                assert!(failures.iter().any(|d| d.starts_with("E312 ")), "{interface}/{eager} {failures:?}");
            }
        }
    }
}

#[test]
fn polling_a_future_from_an_owned_record_preserves_its_obligation_after_import() {
    let source = format!(r#"{DECLARATIONS}
        public type Packet<F> is {{ public child: F }};
        public async fn receive<F: Future>(input: Packet<F>) -> F.Output {{
            let Packet {{ child }} = input;
            child.await
        }}
        public async fn relay_packet<F: Future>(input: Packet<F>) -> F.Output {{ receive(input) }}
    "#);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(FUTURES);
    let failures = errors(&mut checker, &source);
    assert!(failures.is_empty(), "{failures:?}");
    let mut ast = parse(&source);
    checker.commit_resolved_call_targets(&mut ast);
    let poll = ReceiverResultCondition { parameter: 0, protocol: "core.async.future.Future".into(), method: "poll".into() };
    for function in ast.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Function(function) if matches!(function.name.as_str(), "receive" | "relay_packet") => Some(function),
        _ => None,
    }) {
        assert_eq!(checked_borrowed_parameter_results(function), Some(std::slice::from_ref(&poll)));
    }

    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(FUTURES));
        let module = if interface { codegen.collect_declaration_interface(&[&ast]) } else { codegen.compile_module(&ast) }.unwrap();
        let mut wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let reopened = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish_in(FUTURES, &reopened).unwrap();
        wire[6..8].copy_from_slice(&(verum_vbc::format::NOMINAL_AWAITED_RESULTS_VERSION - 1).to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&wire).unwrap_err().to_string().contains("owned nominal inputs"));
        for eager in [false, true] {
            for (expression, allowed) in [("self.external", true), ("&self.inline", false), ("&cx.number", false)] {
                let program = format!(r#"
                    mount core.async.future.{{Poll, Context, Future, Packet, relay_packet}};
                    type Work is {{ external: &Int, inline: Int }};
                    implement Future for Work {{
                        type Output = &Int;
                        fn poll(&mut self, cx: &mut Context) -> Poll<&Int> {{ Poll.Ready({expression}) }}
                    }}
                    async fn run(job: Work) -> &Int {{ relay_packet(Packet {{ child: job }}) }}
                "#);
                let diagnostics = consumer_errors_in(FUTURES, &metadata, &program, eager);
                if allowed {
                    assert!(diagnostics.is_empty(), "{interface}/{eager} {diagnostics:?}");
                } else {
                    assert!(diagnostics.iter().any(|d| d.starts_with("E312 ")), "{interface}/{eager} {diagnostics:?}");
                }
            }
            let scalar = r#"
                mount core.async.future.{Poll, Context, Future, Packet, receive};
                type Countdown is { count: Int };
                implement Future for Countdown {
                    type Output = Int;
                    fn poll(&mut self, cx: &mut Context) -> Poll<Int> {
                        self.count += 1;
                        if self.count > 1 { Poll.Ready(self.count) } else { Poll.Pending }
                    }
                }
                async fn run(job: Countdown) -> Int { receive(Packet { child: job }) }
            "#;
            assert!(consumer_errors_in(FUTURES, &metadata, scalar, eager).is_empty());
            let retaining = r#"
                mount core.async.future.{Poll, Context, Future, Packet, receive};
                type Slot is { saved: &Int };
                type Writer is { slot: &mut Slot };
                implement Future for Writer {
                    type Output = Int;
                    fn poll(&mut self, cx: &mut Context) -> Poll<Int> {
                        self.slot.saved = &cx.number;
                        Poll.Ready(1)
                    }
                }
                async fn run(job: Writer) -> Int { receive(Packet { child: job }) }
            "#;
            let diagnostics = consumer_errors_in(FUTURES, &metadata, retaining, eager);
            assert!(diagnostics.iter().any(|d| d.starts_with("E312 ")), "{interface}/{eager} {diagnostics:?}");
        }
    }
}

#[test]
fn primitive_arguments_of_an_awaited_receiver_survive_a_body_free_import() {
    use verum_ast::ty::ConsumedApplicationPart;

    let source = format!(r#"{DECLARATIONS}
        public type Tagged<F, T> is {{ public child: F, public mark: T, public prior: &Int, public inline: Int }};
        implement<F: Future, T> Future for Tagged<F, T> {{
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {{ Poll.Pending }}
        }}
        public async fn marked<F: Future>(child: F, prior: &Int) -> &Int {{
            Tagged {{ child, mark: true, prior, inline: 17 }}.await
        }}
    "#);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(FUTURES);
    let diagnostics = errors(&mut checker, &source);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let mut ast = parse(&source);
    checker.commit_resolved_call_targets(&mut ast);
    let function = ast.items.iter().find_map(|item| match &item.kind {
        ItemKind::Function(f) if f.name.as_str() == "marked" => Some(f),
        _ => None,
    }).unwrap();
    let conditions = verum_ast::source_signature::awaited_applications(function);
    assert_eq!(conditions.len(), 1);
    assert!(conditions[0].receiver.contains(&ConsumedApplicationPart::Builtin("Bool".into())));
    for name in ["()", "bool", "realm.Bool", "Unknown", "Int{it > 0}", "Int8{}"] {
        assert!(!verum_ast::source_signature::application_builtin(name));
    }
    for name in ["Unit", "Bool", "Text", "Never", "Int64", "Byte", "Float"] {
        assert!(verum_ast::source_signature::application_builtin(name));
    }
    for interface in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(FUTURES));
        let module = if interface { codegen.collect_declaration_interface(&[&ast]) } else { codegen.compile_module(&ast) }.unwrap();
        let mut wire = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&wire).unwrap();
        let metadata = publish_in(FUTURES, &decoded).unwrap();
        wire[6..8].copy_from_slice(&(verum_vbc::format::BUILTIN_RECEIVER_ARGUMENTS_VERSION - 1).to_le_bytes());
        assert!(verum_vbc::deserialize::deserialize_module(&wire).unwrap_err().to_string().contains("builtin receiver arguments require VBC"));
        for eager in [false, true] {
            for (result, permitted) in [("self.prior", true), ("&self.inline", false)] {
                let client = format!(r#"
                    mount core.async.future.{{Future, Poll, Context, marked, Tagged}};
                    type Work is {{ n: Int }};
                    implement Future for Work {{ type Output = Int;
                        fn poll(&mut self, clock: &mut Context) -> Poll<Int> {{ Poll.Ready(self.n) }}
                    }}
                    @specialize implement Future for core.async.future.Tagged<Work, Bool> {{ type Output = &Int;
                        fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {{ Poll.Ready({result}) }}
                    }}
                    async fn run(input: &Int) -> &Int {{ marked(Work {{ n: 1 }}, input) }}
                "#);
                let diagnostics = consumer_errors_in(FUTURES, &metadata, &client, eager);
                if permitted { assert!(diagnostics.is_empty(), "{eager}/{interface}: {diagnostics:?}"); }
                else { assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.starts_with("E312 ")), "{eager}/{interface}: {diagnostics:?}"); }
            }
        }
    }
}
