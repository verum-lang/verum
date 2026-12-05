//! Nominal Future implementations retain their declared Output through imports and projections.
//! These parsed-source controls check both provider registration orders. They do not
//! execute a scheduler or prescribe a nominal carrier for keyword spawn.
use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;

// The operator protocol has a canonical owner; the library handle is a
// separate nominal declaration and must explicitly implement that protocol.
const FUTURE: &str = r#"
    public type Poll<T> is Ready(T) | Pending;
    public type Context is ();
    public type Future is protocol {
        type Output;
        fn poll(&mut self, cx: &mut Context) -> Poll<Self.Output>;
    };
"#;

const TASKS: &str = r#"
    mount core.async.future.{Future, Poll, Context};
    public type Result<T, E> is Ok(T) | Err(E);
    public type JoinError is Cancelled | Panicked;
    public type JoinHandle<T> is { public value: T };
    implement<T> Future for JoinHandle<T> {
        type Output = Result<T, JoinError>;
        fn poll(&mut self, _cx: &mut Context) -> Poll<Result<T, JoinError>> {
            Poll.Pending
        }
    }
    @intrinsic("async_spawn")
    public fn spawn_with_env<F: Future>(future: F) -> JoinHandle<F.Output>;
"#;

const FOREIGN: &str = r#"
    public type JoinHandle<T> is { public value: T };
"#;

const MOUNTS: &str = r#"
    mount core.async.future.Future;
    mount demo.tasks.{Result, JoinError, JoinHandle};
"#;

fn check(body: &str, reverse: bool) -> (TypeChecker, List<Text>) {
    check_with_tasks(body, reverse, TASKS)
}

fn check_with_tasks(body: &str, reverse: bool, tasks: &str) -> (TypeChecker, List<Text>) {
    check_with_providers(body, reverse, tasks, FUTURE)
}

fn check_with_providers(body: &str, reverse: bool, tasks: &str, future: &str) -> (TypeChecker, List<Text>) {
    let consumer = format!("{MOUNTS}\n{body}");
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.main");
    let mut registry = ModuleRegistry::new();
    let mut providers = [
        ("core.async.future", future),
        ("demo.tasks", tasks),
        ("demo.foreign", FOREIGN),
        ("core.base.protocols", "public type Drop is protocol { fn drop(&mut self); };"),
    ];
    let consumer_file = FileId::new(providers.len() as u32);
    let consumer_id = ModuleId::new(providers.len() as u32);
    if reverse {
        providers.reverse();
    }
    for (index, (owner, source)) in providers.iter().enumerate() {
        let file = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file)
            .expect("provider source grammar");
        let id = ModuleId::new(index as u32);
        let path = ModulePath::from_str(owner);
        let mut module = ModuleInfo::new(id, path.clone(), ast.clone(), file, (*source).into());
        module.exports = extract_exports_from_module(&ast, id, &path).expect("provider exports");
        registry.register(module);
    }
    let ast = FastParser::new()
        .parse_module_str(&consumer, consumer_file)
        .expect("consumer source grammar");
    let id = consumer_id;
    let path = ModulePath::from_str("demo.main");
    let mut module = ModuleInfo::new(
        id,
        path.clone(),
        ast.clone(),
        consumer_file,
        consumer.into(),
    );
    module.exports = extract_exports_from_module(&ast, id, &path).expect("consumer exports");
    registry.register(module);
    checker.set_module_registry_direct(registry.clone());
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Mount(import) = &item.kind {
            if let Err(error) = checker.process_import(import, "demo.main", &registry) {
                errors.push(format!("import: {error:?}").into());
            }
        }
    }
    for item in &ast.items {
        let result = match &item.kind {
            ItemKind::Type(decl) => checker.register_type_declaration(decl),
            ItemKind::Impl(decl) => checker.register_impl_block(decl),
            ItemKind::Function(decl) => checker.register_function_signature(decl),
            _ => continue,
        };
        if let Err(error) = result {
            errors.push(format!("declaration: {error:?}").into());
        }
    }
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("body: {} {error:?}", error.to_diagnostic().code().unwrap_or("?")).into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| Text::from(format!("deferred: {} {e:?}", e.to_diagnostic().code().unwrap_or("?")))),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| Text::from(format!("diagnostic: {} {e:?}", e.to_diagnostic().code().unwrap_or("?")))),
    );
    (checker, errors)
}

fn accepts(source: &str) {
    let mut failures = List::new();
    for reverse in [false, true] {
        let (_, errors) = check(source, reverse);
        if !errors.is_empty() {
            failures.push(Text::from(format!("reverse={reverse}: {errors:?}")));
        }
    }
    assert!(failures.is_empty(), "{failures:?}");
}

fn refuses_type_mismatch(source: &str) {
    for reverse in [false, true] {
        let (_, errors) = check(source, reverse);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("Mismatch") || e.contains("E400")),
            "reverse={reverse}: expected a type refusal, got {errors:?}"
        );
        assert!(
            !errors
                .iter()
                .any(|e| e.starts_with("import:") || e.starts_with("declaration:")),
            "reverse={reverse}: refusal must come from the tested expression: {errors:?}"
        );
    }
}

#[test]
fn declared_handle_await_preserves_the_outer_task_result() {
    accepts(
        r#"
        async fn probe(handle: JoinHandle<Int>) -> Result<Int, JoinError> {
            handle.await
        }
    "#,
    );
}

#[test]
fn record_projection_await_preserves_the_same_associated_output() {
    accepts(
        r#"
        type Held is { handle: JoinHandle<Int> };
        async fn probe(held: Held) -> Result<Int, JoinError> { held.handle.await }
    "#,
    );
}

#[test]
fn renamed_handle_import_uses_the_declared_future_implementation() {
    accepts(
        r#"
        mount demo.tasks.{JoinHandle as Ticket};
        async fn probe(handle: Ticket<Int>) -> Result<Int, JoinError> { handle.await }
    "#,
    );
}

#[test]
fn a_nested_child_result_keeps_both_result_layers() {
    accepts(
        r#"
        async fn probe(handle: JoinHandle<Result<Int, Text>>) -> Result<Result<Int, Text>, JoinError> {
            handle.await
        }
    "#,
    );
}

#[test]
fn a_foreign_same_leaf_handle_stays_an_ordinary_value() {
    accepts(
        r#"
        mount demo.foreign.{JoinHandle as ForeignHandle};
        async fn probe(handle: ForeignHandle<Int>) -> ForeignHandle<Int> { handle.await }
    "#,
    );
}

#[test]
fn a_foreign_same_leaf_handle_does_not_unwrap_by_spelling() {
    refuses_type_mismatch(
        r#"
        mount demo.foreign.{JoinHandle as ForeignHandle};
        async fn probe(handle: ForeignHandle<Int>) -> Int { handle.await }
    "#,
    );
}

#[test]
fn an_actual_handle_cannot_drop_the_outer_result_layer() {
    refuses_type_mismatch(
        r#"
        async fn probe(handle: JoinHandle<Int>) -> Int { handle.await }
    "#,
    );
}

#[test]
fn eager_async_calls_continue_to_return_their_plain_value() {
    accepts(
        r#"
        async fn child() -> Int { 41 }
        fn main() {
            let before_await: Int = child();
            let after_await: Int = child().await;
        }
    "#,
    );
}

#[test]
fn fixed_array_element_preserves_the_declared_future_output() {
    accepts(
        r#"
        async fn probe(handles: [JoinHandle<Int>; 1]) -> Result<Int, JoinError> {
            handles[0].await
        }
    "#,
    );
}

#[test]
fn imported_spawn_signature_preserves_its_future_output_projection() {
    accepts(
        r#"
        mount demo.tasks.{spawn_with_env as submit};
        async fn probe(input: JoinHandle<Int>) -> Result<Result<Int, JoinError>, JoinError> {
            submit(input).await
        }
    "#,
    );
}

#[test]
fn await_uses_the_selected_future_output_under_caller_premises() {
    let declarations = r#"
        mount core.async.future.{Poll, Context};
        type Envelope<T, F: Future<Output=T>> is { public inner: F };
        implement<T, F: Future<Output=T>> Future for Envelope<T, F> {
            type Output = T;
            fn poll(&mut self, cx: &mut Context) -> Poll<T> { self.inner.poll(cx) }
        }
    "#;
    accepts(&format!("{declarations}
        async fn project<T,F:Future<Output=T>>(item:Envelope<T,F>)->T {{item.await}}
        async fn direct<T,F:Future<Output=T>>(item:F)->T {{item.await}}
    "));
    refuses_type_mismatch("async fn wrong<F:Future<Output=Int>>(item:F)->Text {item.await}");
    refuses_type_mismatch("async fn invented<T>(item:T)->Int {item.await}");
}

#[test]
fn an_unrelated_output_member_cannot_own_the_await_operator() {
    let source = r#"
        type Decoy is protocol { type Output; };
        async fn project<F: Future<Output=Int> + Decoy<Output=Text>>(item:F)->Int {
            item.await
        }
    "#;
    accepts(source);
    refuses_type_mismatch(&source.replace("->Int", "->Text"));
    let ambiguous = source.replace("->Int", "->F.Output");
    for reverse in [false, true] {
        let (_, errors) = check(&ambiguous, reverse);
        assert!(errors.iter().any(|error| error.contains("E405")
            || error.contains("E400") && error.contains("Output")), "{errors:?}");
    }
}

#[test]
fn constructing_a_future_recovers_only_the_outputs_proved_by_its_fields() {
    let declarations = r#"
        mount core.async.future.{Poll, Context};
        type Pair<A, B, X:Future<Output=A>, Y:Future<Output=B>> is { first:X, second:Y };
        implement<A,B,X:Future<Output=A>,Y:Future<Output=B>> Future for Pair<A,B,X,Y> {
            type Output = (A,B);
            fn poll(&mut self, _cx:&mut Context)->Poll<(A,B)> { Poll.Pending }
        }
    "#;
    accepts(&format!("{declarations}
        async fn collect<A,B,X:Future<Output=A>,Y:Future<Output=B>>(x:X,y:Y)->(A,B) {{
            Pair {{first:x, second:y}}.await
        }}
    "));
    refuses_type_mismatch(&format!("{declarations}
        async fn swapped<A,B,X:Future<Output=A>,Y:Future<Output=B>>(x:X,y:Y)->(B,A) {{
            Pair {{first:x, second:y}}.await
        }}
    "));
}

#[test]
fn structural_await_distinguishes_a_nominal_future_from_a_tuple_implementation() {
    accepts(r#"
        async fn plain<A,B>(pair:(A,B))->(A,B) { pair.await }
        async fn callable<F>(f:fn(F)->Int)->fn(F)->Int { f.await }
    "#);
    let implemented = r#"
        mount core.async.future.{Poll, Context};
        implement Future for (Int,Int) {
            type Output = Bool;
            fn poll(&mut self, _cx:&mut Context)->Poll<Bool> { Poll.Ready(true) }
        }
    "#;
    accepts(&format!("{implemented} async fn actual(pair:(Int,Int))->Bool {{ pair.await }}"));
    refuses_type_mismatch(&format!("{implemented} async fn wrong(pair:(Int,Int))->(Int,Int) {{ pair.await }}"));
}

#[test]
fn composed_outputs_keep_the_projection_owner_of_each_implementation_parameter() {
    let declarations = r#"
        mount core.async.future.{Poll, Context};
        type Pair<X:Future,Y:Future> is { first:X, second:Y };
        implement<X:Future,Y:Future> Future for Pair<X,Y> {
            type Output = (X.Output,Y.Output);
            fn poll(&mut self, _cx:&mut Context)->Poll<(X.Output,Y.Output)> { Poll.Pending }
        }
        type Other is protocol { type Output; };
        implement<T> Other for JoinHandle<T> { type Output=Bool; }
        implement<X:Future,Y:Future> Other for Pair<X,Y> { type Output=Bool; }
        fn pair<X:Future,Y:Future>(x:X,y:Y)->Pair<X,Y> { Pair {first:x,second:y} }
    "#;
    let probe = r#"
        async fn unpack<A,X:Future<Output=A>>(f:Pair<Pair<X,JoinHandle<Bool>>,JoinHandle<Int>>)->A {
            let ((value, status), outer) = f.await;
            let first: Result<Bool,JoinError> = status;
            let second: Result<Int,JoinError> = outer;
            value
        }
        async fn compose<A,B,C,X:Future<Output=A>,Y:Future<Output=B>,Z:Future<Output=C>>(
            x:X,y:Y,z:Z
        )->(A,B,C) {
            let ((a,b),c) = pair(pair(x,y),z).await;
            (a,b,c)
        }
    "#;
    accepts(&format!("{declarations}{probe}"));
    refuses_type_mismatch(&format!("{declarations}{}",
        probe.replace("first: Result<Bool,JoinError>", "first: Bool")));
    let provider = format!("{TASKS}\n{}", declarations
        .replace("type Pair<", "public type Pair<")
        .replace("fn pair<", "public fn pair<"));
    for reverse in [false, true] {
        let source = format!("mount demo.tasks.{{Pair, pair as group}}; type Output is {{ exit:Int }}; {}",
            probe.replace("pair(pair(x,y),z)", "group(group(x,y),z)"));
        let (_, errors) = check_with_tasks(&source, reverse, &provider);
        assert!(errors.is_empty(), "imported reverse={reverse}: {errors:?}");
    }
}

#[test]
fn equal_concrete_receivers_do_not_merge_distinct_component_protocols() {
    let declarations = r#"
        mount core.async.future.{Poll,Context};
        type Left is protocol { type Item; };
        type Right is protocol { type Item; };
        type Value is { value:Int };
        implement Left for Value { type Item=Int; }
        implement Right for Value { type Item=Bool; }
        type Both<A:Left,B:Right> is { first:A, second:B };
        implement<A:Left,B:Right> Future for Both<A,B> {
            type Output=(A.Item,B.Item);
            fn poll(&mut self,_cx:&mut Context)->Poll<(A.Item,B.Item)> { Poll.Pending }
        }
    "#;
    accepts(&format!("{declarations} async fn read(f:Both<Value,Value>)->(Int,Bool) {{ f.await }}"));
    refuses_type_mismatch(&format!("{declarations} async fn read(f:Both<Value,Value>)->(Bool,Int) {{ f.await }}"));
}

#[test]
fn await_tracks_the_source_of_a_concrete_poll_result() {
    let mounts = "mount core.async.future.{Poll,Context};";
    let declaration = |poll: &str| format!(r#"
        {mounts}
        type Job is {{ outside: &Int, value: Int }};
        implement Future for Job {{
            type Output = &Int;
            fn poll(&mut self, _cx: &mut Context) -> Poll<&Int> {{ Poll.Ready({poll}) }}
        }}
    "#);
    let stored = declaration("self.outside");
    let inline = declaration("&self.value");
    let clock = format!(r#"
        {mounts}
        type Work is {{ value: Int }};
        implement Future for Work {{
            type Output = &Context;
            fn poll(&mut self, cx: &mut Context) -> Poll<&Context> {{ Poll.Ready(&*cx) }}
        }}
    "#);
    let recursive = declaration("async { Job { outside: self.outside, value: 0 }.await }");
    let eager = "async fn echo(x:&Int)->&Int {x}".to_owned();
    let cases = [
        (&stored, "async fn get(n:&Int)->&Int { Job {outside:n, value:0}.await }", None),
        (&stored, "async fn get(n:&Int)->&Int { let mut j=Job{outside:n,value:0}; let r=j.await; j.value=3; r }", None),
        (&inline, "async fn read(n:&Int)->Int { let mut j=Job{outside:n,value:73}; *j.await }", None),
        (&inline, "async fn get(j:&mut Job)->&Int { (*j).await }", None),
        (&stored, "async fn bad()->&Int { let n=1; Job{outside:&n,value:0}.await }", Some("E312")),
        (&inline, "async fn bad(n:&Int)->Int { *Job{outside:n,value:0}.await }", Some("E312")),
        (&inline, "async fn bad(n:&Int)->&Int { let mut j=Job{outside:n,value:1}; j.await }", Some("E312")),
        (&inline, "async fn bad(n:&Int)->Int { let mut j=Job{outside:n,value:1}; let r=j.await; j.value=2; *r }", Some("E310")),
        (&inline, "async fn bad(n:&Int)->Int { let mut j=Job{outside:n,value:1}; let a=j.await; let b=j.await; *a+*b }", Some("E310")),
        (&clock, "async fn bad()->&Context { Work{value:1}.await }", Some("E312")),
        (&recursive, "async fn bad(n:&Int)->&Int { Job{outside:n,value:0}.await }", Some("E312")),
        (&eager, "async fn read(n:&Int)->&Int { echo(n).await }", None),
        (&eager, "async fn bad()->&Int { let n=1; echo(&n).await }", Some("E312")),
        (&eager, "async fn bad()->&Int { let n=1; let v=echo(&n).await; v }", Some("E312")),
    ];
    for (provider, source, expected) in cases {
        for reverse in [false, true] {
            let (_, errors) = check(&format!("{provider}\n{source}"), reverse);
            match expected {
                None => assert!(errors.is_empty(), "{source}: {errors:?}"),
                Some(code) => assert!(
                    !errors.is_empty() && errors.iter().all(|e| e.as_str().split_whitespace().nth(1) == Some(code)),
                    "{source}: {errors:?}"
                ),
            }
        }
    }
}

#[test]
fn a_poll_observer_can_pass_existing_data_to_its_stored_callback() {
    let source = r#"
        mount core.async.future.{Poll,Context};
        type Job is { external: &Int, local: Int };
        implement Future for Job {
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {
                clock.signal().notify();
                Poll.Ready(self.external)
            }
        }
        async fn read(input: &Int) -> &Int { Job { external: input, local: 3 }.await }
    "#;
    for (argument, signature, result, permitted) in [
        ("self.number", "Int", "self.external", true),
        ("&self.number", "&Int", "self.external", false),
        ("self.number", "Int", "&self.local", false),
    ] {
        let observer = format!(r#"
            public type Signal is {{ number: Int, emit: fn({signature}) -> Unit }};
            implement Signal {{ public fn notify(&self) {{ (self.emit)({argument}); }} }}
            public type Context is {{ active: &Signal }};
            implement Context {{ public fn signal(&self) -> &Signal {{ self.active }} }}
        "#);
        let future = FUTURE.replace("public type Context is ();", &observer);
        for reverse in [false, true] {
            let (_, errors) = check_with_providers(&source.replace("self.external", result), reverse, TASKS, &future);
            if permitted {
                assert!(errors.is_empty(), "{argument}, {result}: {errors:?}");
            } else {
                assert!(!errors.is_empty() && errors.iter().all(|error|
                    error.as_str().split_whitespace().nth(1) == Some("E312")), "{argument}, {result}: {errors:?}");
            }
        }
    }
}

#[test]
fn a_copied_notification_record_requires_known_cleanup() {
    let source = r#"
        mount core.async.future.{Poll,Context};
        type Job is { external: &Int };
        implement Future for Job {
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {
                clock.signal().notify();
                Poll.Ready(self.external)
            }
        }
        async fn read(input: &Int) -> &Int { Job { external: input }.await }
    "#;
    for (destruction, accepted) in [
        ("", true),
        ("implement Drop for Message { fn drop(&mut self) {} }", false),
    ] {
        let observers = format!(r#"
            public type Message is {{ number: Int, emit: fn(Int) -> Unit }};
            {destruction}
            public type Signal is {{ item: Message }};
            implement Signal {{ public fn notify(&self) {{
                let message: Message = self.item;
                (message.emit)(message.number);
            }} }}
            public type Context is {{ active: &Signal }};
            implement Context {{ public fn signal(&self) -> &Signal {{ self.active }} }}
        "#);
        let provider = format!("mount core.base.protocols.Drop; {}", FUTURE.replace("public type Context is ();", &observers));
        for reverse in [false, true] {
            let (_, errors) = check_with_providers(source, reverse, TASKS, &provider);
            if accepted {
                assert!(errors.is_empty(), "{errors:?}");
            } else {
                assert!(!errors.is_empty() && errors.iter().all(|error|
                    error.as_str().split_whitespace().nth(1) == Some("E312")), "{errors:?}");
            }
        }
    }
}

#[test]
fn a_published_generic_await_requires_a_selected_poll_for_reference_payloads() {
    let prelude = "mount core.async.future.{Poll,Context};";
    for (selected, allow) in [("self.prior", true), ("&self.n", false)] {
        let source = format!(r#"
            {prelude}
            type Packet is {{ reference: &Int }};
            type Work is {{ n: Int, prior: &Int }};
            implement Future for Work {{
                type Output = Packet;
                fn poll(&mut self, clock: &mut Context) -> Poll<Packet> {{
                    Poll.Ready(Packet {{ reference: {selected} }})
                }}
            }}
            async fn read<F: Future>(spare: F, external: &Int) -> Packet {{
                Work {{ n: 73, prior: external }}.await
            }}
        "#);
        for reverse in [false, true] {
            let (_, diagnostics) = check(&source, reverse);
            if allow {
                assert!(diagnostics.is_empty(), "{diagnostics:?}");
            } else {
                assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.contains("E312")), "{diagnostics:?}");
            }
        }
    }
    let packet = r#"
        mount core.async.future.{Poll,Context};
        type Number is { n:Int };
        implement Future for Number { type Output = Int; fn poll(&mut self, clock: &mut Context) -> Poll<Int> { Poll.Ready(1) } }
        type Packet<F> is { input: F, external: &Int, marker: Int };
        implement<F: Future> Future for Packet<F> {
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> { Poll.Ready(self.external) }
        }
        async fn apply<F: Future>(input: F, prior: &Int) -> &Int {
            Packet { input: input, external: prior, marker: 0 }.await
        }
        async fn run(prior: &Int) -> &Int { apply(Number { n: 1 }, prior) }
    "#;
    for (field, allowed) in [("self.external", true), ("&self.marker", false)] {
        let source = packet.replace("Poll.Ready(self.external)", &format!("Poll.Ready({field})"));
        for reverse in [false, true] {
            let (_, diagnostics) = check(&source, reverse);
            if allowed { assert!(diagnostics.is_empty(), "{diagnostics:?}"); }
            else { assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.contains("E312")), "{diagnostics:?}"); }
        }
    }
    let local_receiver = r#"
        type Gate is { tag: Int };
        implement Gate { async fn get<F: Future>(self, input: F) -> &Int { &self.tag } }
    "#;
    for reverse in [false, true] {
        let (_, diagnostics) = check(local_receiver, reverse);
        assert!(diagnostics.iter().any(|d| d.contains("E312")), "{diagnostics:?}");
    }
    accepts("async fn value<F: Future<Output=Int>>(job: F) -> Int { let erased: dyn Future<Output=Int> = job; erased.await }");
    let erased = "async fn borrow<F: Future<Output=&Int>>(job: F) -> &Int { let erased: dyn Future<Output=&Int> = job; erased.await }";
    for reverse in [false, true] {
        let (_, diagnostics) = check(erased, reverse);
        assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.contains("E312")), "{diagnostics:?}");
    }
}

#[test]
fn imported_poll_uses_its_own_checked_call_targets() {
    let job = r#"
        public type Delivery is { public stored: &Int, public ready: Bool, public number: Int };
        fn available(ready: Bool) -> Bool { ready }
        implement Future for Delivery {
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> {
                if available(self.ready) { return Poll.Ready(RETURNED); }
                Poll.Pending
            }
        }
    "#;
    let client = r#"
        mount demo.tasks.Delivery;
        fn available(_ready: Bool) -> Bool { false }
        async fn read(input: &Int) -> &Int {
            Delivery { stored: input, ready: true, number: 0 }.await
        }
    "#;
    for (result, accepted) in [("self.stored", true), ("&self.number", false)] {
        let tasks = format!("{TASKS}\n{}", job.replace("RETURNED", result));
        for reverse in [false, true] {
            let (_, errors) = check_with_tasks(client, reverse, &tasks);
            if accepted {
                assert!(errors.is_empty(), "{errors:?}");
            } else {
                assert!(!errors.is_empty() && errors.iter().all(|e| e.contains("E312")), "{errors:?}");
            }
        }
    }

    let storing = job
        .replace("fn available(ready: Bool) -> Bool { ready }",
            "fn available(clock: &mut Context, value: &Int) -> Bool { clock.saved = value; true }")
        .replace("available(self.ready)", "available(clock, &self.number)")
        .replace("RETURNED", "self.stored");
    let tasks = format!("{TASKS}\n{storing}");
    let future = FUTURE.replace("public type Context is ();",
        "public type Context is { public saved: &Int };");
    for reverse in [false, true] {
        let (_, errors) = check_with_providers(client, reverse, &tasks, &future);
        assert!(!errors.is_empty() && errors.iter().all(|e| e.contains("E312")), "{errors:?}");
    }
}

#[test]
fn concrete_await_tracks_loans_inside_aggregate_outputs() {
    for (output, make) in [
        ("Packet", "Packet { reference: ORIGIN }"),
        ("(Int, &Int)", "(1, ORIGIN)"),
        ("Envelope<&Int>", "Envelope.Present(ORIGIN)"),
    ] {
        for (origin, permitted) in [("self.external", true), ("&self.inline", false)] {
            let make = make.replace("ORIGIN", origin);
            let source = format!(r#"
                mount core.async.future.{{Poll, Context}};
                type Packet is {{ reference: &Int }};
                type Envelope<A> is Missing | Present(A);
                type Job is {{ inline: Int, external: &Int }};
                implement Future for Job {{
                    type Output = {output};
                    fn poll(&mut self, clock: &mut Context) -> Poll<{output}> {{
                        Poll.Ready({make})
                    }}
                }}
                async fn read(input: &Int) -> {output} {{
                    Job {{ inline: 7, external: input }}.await
                }}
            "#);
            for reverse in [false, true] {
                let (_, diagnostics) = check(&source, reverse);
                if permitted {
                    assert!(diagnostics.is_empty(), "{output} from {origin}: {diagnostics:?}");
                } else {
                    assert!(!diagnostics.is_empty() && diagnostics.iter().all(|d| d.contains("E312")),
                        "{output} from {origin}: {diagnostics:?}");
                }
            }
        }
    }
}
#[test]
fn factory_future_checks_the_selected_poll_and_keeps_captured_loans() {
    let program = r#"
        mount core.async.future.{Poll,Context};
        type Ticket is { number: Int, external: &Int };
        implement Future for Ticket {
            type Output = &Int;
            fn poll(&mut self, clock: &mut Context) -> Poll<&Int> { Poll.Ready(SELECTED) }
        }
        async fn finish<F: Future>(factory: fn() -> F) -> F.Output {
            let attempt = factory();
            attempt.await
        }
        async fn apply(external: &Int) -> &Int { BODY }
    "#;
    for (selected, body, valid) in [
        ("self.external", "finish(|| Ticket { number: 73, external })", true),
        ("&self.number", "finish(|| Ticket { number: 73, external })", false),
        ("self.external", "let short = 31; finish(|| Ticket { number: 73, external: &short })", false),
        ("self.external", "let short = 31; let saved = &short; finish(move || Ticket { number: 73, external: saved })", false),
    ] {
        let source = program.replace("SELECTED", selected).replace("BODY", body);
        for reverse in [false, true] {
            let (_, diagnostics) = check(&source, reverse);
            if valid {
                assert!(diagnostics.is_empty(), "{body}: {diagnostics:?}");
            } else {
                assert!(diagnostics.iter().any(|d| d.contains("E312")), "{selected}, {body}: {diagnostics:?}");
            }
        }
    }
}
