//! Keep evaluated-origin safety compatible with the actual source library.
//! Reuse the release roster and source checker; no declarations or bodies are
//! replaced with fixture versions and every named module is checked in full.
use super::*;

#[test]
fn pushing_into_a_growing_deque_transfers_only_the_element_loans() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module ring_append; mount core.collections.deque.Deque; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "ring_append", &module, &registry)
    };
    for push in ["push_back", "push_front"] {
        let transfer = format!("fn collect<T>(value:T) -> Deque<T> {{
            let mut queue:Deque<T> = Deque.new(); queue.{push}(value); queue }}");
        check(&transfer).unwrap_or_else(|errors| panic!("{push}: {errors:#?}"));
        let escaped = format!("fn invalid(mut queue:Deque<&Int>)->Deque<&Int> {{
            let short=73; queue.{push}(&short); queue }}");
        let errors = check(&escaped).expect_err("the installed reference still borrows its source");
        assert!(errors.iter().any(|e| e.code() == Some("E312") && e.message().contains("short")), "{errors:#?}");
    }
}

#[test]
fn nested_deque_writes_check_the_selected_body_and_preserve_loans() {
    // A nested scheduling branch selects a real method whose conditional
    // growth path calls another receiver. Keep the ordinary libtest stack.
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let source = r#"module nested_queue;
        mount core.collections.deque.Deque;
        fn collect(mut queue: Deque<&Int>, item: &Int, active: Bool) -> Deque<&Int> {
            let short = 73;
            loop {
                while active {
                    if active {
                        while active {
                            match active {
                                true => { queue.push_back(item); },
                                false => break,
                            }
                            break;
                        }
                    }
                    break;
                }
                break;
            }
            queue
        }"#;
    let check = |text: &str| {
        let module = Parser::new(text).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "nested_queue", &module, &registry)
    };
    check(source).expect("a queue can return the incoming loan");
    let escaped = source.replace("push_back(item)", "push_back(&short)");
    let errors = check(&escaped).expect_err("a stored local cannot leave its scope");
    assert!(
        errors.iter().any(|e| e.code() == Some("E312") && e.message().contains("short")),
        "{errors:#?}"
    );
}

#[test]
fn cloning_a_borrowed_deque_element_retains_its_owner() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module loan_probe; mount core.collections.deque.Deque;
            mount core.collections.list.List; mount core.base.protocols.Clone; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "loan_probe", &module, &registry)
    };
    check("fn copy<T:Clone>(queue:&Deque<T>, i:Int)->List<T> {
        let item:&T=queue.index(i); let mut out:List<T> = [];
        out.push(item.clone()); out
    }").expect("the borrowed element and its payload live in the caller");
    check("fn copy<T:Clone>(queue:&Deque<T>, i:Int)->List<T> {
        let mut out:List<T> = []; out.push(queue.index(i).clone()); out
    }").expect("an inline receiver carries the same loans as the named element");
    check("fn copy<T:Clone>(source:&List<T>)->Deque<T> { Deque.from_list(source) }")
        .expect("clones can keep references into the incoming list");
    check("fn fill<T:Clone>(out:&mut Deque<T>, source:&T) { out.resize(3,source); }")
        .expect("the caller supplies the exemplar");
    check("fn join<T:Clone>(items:&Deque<T>, source:&T)->Deque<T> { items.intersperse(source) }")
        .expect("both inputs are borrowed from the caller");
    // Direct `Clone.clone(@noescape &self) -> Self` guarantees that cloning a local
    // slot cannot return a reference to that slot itself; it can only preserve loans
    // already stored inside `T`'s payload (which belong to the caller here).
    for body in [
        "fn copy<T:Clone>(item:T)->List<T> {
            let ptr=&item; let mut out:List<T> = []; out.push(ptr.clone()); out }",
        "fn copy<T:Clone>(queue:Deque<T>, i:Int)->List<T> {
            let item:&T=queue.index(i); let mut out:List<T> = []; out.push(item.clone()); out }",
        "fn copy<T:Clone>(queue:Deque<T>, i:Int)->List<T> {
            let mut out:List<T> = []; out.push(queue.index(i).clone()); out }",
    ] {
        check(body).unwrap_or_else(|errors| panic!("@noescape Clone.clone should accept `{body}`: {errors:#?}"));
    }
    // Negative controls:
    // 1. Deque methods without `@noescape` on their borrowed exemplar still reject local borrows (E312).
    // 2. Cloning a value whose payload contains a short local reference still retains that owner (E312).
    // 3. A protocol method without `@noescape &self` may still return a loan of its own slot (E312).
    for body in [
        "fn fill<T:Clone>(out:&mut Deque<T>, local:T) { out.resize(3,&local); }",
        "fn join<T:Clone>(items:&Deque<T>, local:T)->Deque<T> { items.intersperse(&local) }",
        "fn copy<T:Clone>(value:T)->Deque<T> {
            let local:List<T> = [value]; Deque.from_list(&local) }",
        "type RefBox is { ptr: &Int };
         implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
         fn fill_leak(out:&mut Deque<RefBox>) { let short = 7; let local = RefBox { ptr: &short }; out.resize(3, &local); }",
        "type RefBox is { ptr: &Int };
         implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
         fn join_leak(items:&Deque<RefBox>)->Deque<RefBox> { let short = 7; let local = RefBox { ptr: &short }; items.intersperse(&local) }",
        "type RefBox is { ptr: &Int };
         implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
         fn copy_leak()->Deque<RefBox> { let short = 7; let local:List<RefBox> = [RefBox { ptr: &short }]; Deque.from_list(&local) }",
        "type RefBox is { ptr: &Int };
         implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
         fn ptr_leak()->List<RefBox> { let short = 7; let item = RefBox { ptr: &short }; let ptr = &item; let mut out:List<RefBox> = []; out.push(ptr.clone()); out }",
        "type RefBox is { ptr: &Int };
         implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
         fn queue_leak()->List<RefBox> { let short = 7; let mut queue:Deque<RefBox> = Deque.new(); queue.push_back(RefBox { ptr: &short }); let mut out:List<RefBox> = []; out.push(queue.index(0).clone()); out }",
        "type UnscopedDup is protocol { fn dup(&self) -> Self; };
         fn dup_leak<T:UnscopedDup>(item:T)->List<T> { let ptr = &item; let mut out:List<T> = []; out.push(ptr.dup()); out }",
    ] {
        let errors = check(body).expect_err("an unscoped borrow or cloned short payload must be rejected");
        assert!(errors.iter().any(|error| error.code() == Some("E312")), "{body}: {errors:#?}");
    }
}

#[test]
fn deque_callbacks_retain_loans_from_the_receiver_seed_and_capture() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module bounded_deque;
            mount core.collections.deque.Deque;
            mount core.base.protocols.Clone;
            type Item is {{ number:Int }};
            fn marker(item:&Item)->&Int {{ &item.number }}
            fn latest(prev:&Int,item:&Item)->&Int {{ if *prev>item.number {{prev}} else {{&item.number}} }}
            {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "bounded_deque", &module, &registry)
    };
    check("fn keep(q:&Deque<Item>, seed:&Int)->&Int { q.fold(seed,latest) }")
        .expect("the selected reference can come from either input");
    check("fn keep(q:&Deque<Item>, capture:&Int)->Deque<&Int> { q.map(|item| capture) }")
        .expect("the returned deque can retain the incoming captured loan");
    check("fn build<T:Clone,F:fn()->T>(input:&T, make:F)->Deque<T> {
        let mut out:Deque<T> = Deque.new(); out.push_back(make()); out.push_back(input.clone()); out }")
        .expect("transferring a generated owner preserves the incoming shared exemplar");
    check("fn build_owned<T:Clone,F:fn()->T>(input:T, make:F)->Deque<T> {
        let mut out:Deque<T> = Deque.new(); out.push_back(make()); out.push_back(input.clone()); out }")
        .expect("@noescape Clone.clone on an owned parameter preserves only its incoming payload loans");
    for (body, short) in [
        ("fn bad(q:&Deque<Item>)->&Int { let local=73; q.fold(&local,latest) }", "local"),
        ("fn bad(q:Deque<Item>)->Deque<&Int> { q.map(marker) }", "q"),
        ("fn bad(q:&Deque<Item>)->Deque<&Int> { let local=73; let p=&local; q.map(|item| p) }", "local"),
        ("type RefBox is { ptr: &Int };
          implement Clone for RefBox { fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } } }
          fn bad<F:fn()->RefBox>(make:F)->Deque<RefBox> {
            let short = 73; let input = RefBox { ptr: &short };
            let mut out:Deque<RefBox> = Deque.new(); out.push_back(make()); out.push_back(input.clone()); out }", "short"),
    ] {
        let errors = check(body).expect_err("the callback can retain this source");
        assert!(errors.iter().any(|error| error.code() == Some("E312") && error.message().contains(short)),
            "{body}: {errors:#?}");
    }
}

#[test]
fn collecting_owned_values_requires_only_the_declared_iterator() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module deque_cursor;
            mount core.collections.deque.Deque; mount core.collections.list.List;
            mount core.base.maybe.Maybe;
            mount core.base.iterator.{{Iterator, FromIterator, IntoIterator, range}};
            type Counter is {{ current:Int }};
            implement Iterator for Counter {{
                type Item=Int;
                fn next(&mut self)->Maybe<Int> {{
                    if self.current>=3 {{ return Maybe.None; }}
                    let item=self.current; self.current+=1; Maybe.Some(item)
                }}
            }} {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "deque_cursor", &module, &registry)
    };
    check("fn from_range()->Deque<Int> { Deque<Int>.from_iter(range(0,3).into_iter()) }
        fn from_cursor()->Deque<Int> { Deque<Int>.from_iter(Counter {current:0}) }")
        .expect("a cursor that provides next alone can produce owned integers");
    let refused = check("fn short()->Deque<&Int> {
        let local=73; let values:List<&Int> = [&local]; Deque<&Int>.from_iter(values.into_iter()) }")
        .expect_err("a collected short local still expires");
    assert!(refused.iter().any(|error| error.code() == Some("E312") && error.message().contains("local")),
        "{refused:#?}");
}

#[test]
fn owned_iteration_transfers_element_loans_to_the_destination() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module loan_probe; mount core.collections.list.List; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "loan_probe", &module, &registry)
    };
    let legal = "fn append<T>(mut out: List<T>, other: List<T>) -> List<T> {
        for item in other { out.push(item); } out }";
    check(legal).unwrap_or_else(|errors| panic!("{legal}: {errors:#?}"));
    check("fn keep(source:&Int) -> List<&Int> {
        let mut items:List<&Int> = List.new(); items.push(source);
        let mut out:List<&Int> = List.new(); for item in items { out.push(item); } out
    }").expect("the stored reference can still reach its caller");
    for escaping in [
        "fn escape() -> List<&Int> { let local = 7; let mut items: List<&Int> = List.new();
         items.push(&local); let mut out: List<&Int> = List.new();
         for item in items { out.push(item); } out }",
        "fn escape() -> List<&Int> { let mut out: List<&Int> = List.new(); {
         let local = 7; let mut items: List<&Int> = List.new(); items.push(&local);
         for item in items { out.push(item); } } out }",
        "fn escape() -> List<&Int> { let mut out: List<&Int> = List.new(); {
         let mut items: List<Int> = List.new(); items.push(7);
         for item in &items { out.push(item); } } out }",
        "fn escape(input:&Int) -> List<&&Int> { let mut out:List<&&Int> = List.new(); {
         let mut items:List<&Int> = List.new(); items.push(input);
         for ref current in items { out.push(current); } } out }",
    ] {
        let errors = check(escaping).expect_err(escaping);
        assert!(errors.iter().any(|error| error.code() == Some("E312")), "{escaping}: {errors:#?}");
    }
    let owner = "core.term.app.command";
    let command = registry.read().get_by_path(owner).unwrap().ast.clone();
    check_source_module(&mut phase.configured_checker(), owner, &command, &registry)
        .unwrap_or_else(|errors| panic!("{owner}: {errors:#?}"));
}

#[test]
fn polling_an_owned_element_cannot_return_a_reference_after_removing_its_owner() {
    let session = crate::Session::new(crate::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let provider = "module loan_probe; mount core.collections.list.List;
        mount core.async.future.Future; mount core.async.poll.Poll; mount core.async.waker.Context;
        type FieldFuture is { value: Int };
        implement Future for FieldFuture {
            type Output = &Int;
            fn poll(&mut self, cx:&mut Context) -> Poll<&Int> { Poll.Ready(&self.value) }
        }";
    let check = |consumer: &str| {
        let source = format!("{provider}\n{consumer}");
        let id = session.load_source_string(&source, "loan_probe.vr".into()).unwrap();
        let module = verum_fast_parser::FastParser::new().parse_module_str(&source, id).unwrap();
        check_source_types(&mut phase.configured_checker(), "loan_probe", &module, &registry,
            |error| error.to_diagnostic_with_span(Some(|span| session.convert_span(span))))
    };
    check("fn read(f:&mut FieldFuture,cx:&mut Context)->Int {
        match f.poll(cx) { Poll.Ready(value)=>*value, Poll.Pending=>0 }
    }").expect("the field is live while its future is borrowed");
    check("fn read_at(mut items:List<FieldFuture>,cx:&mut Context,i:Int)->Int {
        let copied = match items[i].poll(cx) { Poll.Ready(value)=>*value, Poll.Pending=>0 };
        items.remove(i); copied
    }").expect("a scalar copied while the future is live survives its removal");
    check("type NumberFuture is { value:Int }; implement Future for NumberFuture {
        type Output=Int; fn poll(&mut self,cx:&mut Context)->Poll<Int> { Poll.Ready(self.value) }
    } fn take(mut items:List<NumberFuture>,cx:&mut Context,i:Int)->Int {
        match items[i].poll(cx) { Poll.Ready(n)=>{ items.remove(i); n }, Poll.Pending=>0 }
    }").expect("a result independent of the future permits removal inside the ready arm");
    let local = check("fn leak(cx:&mut Context, fallback:&Int)->&Int {
        let mut local=FieldFuture {value:7};
        match local.poll(cx) { Poll.Ready(value)=>value, Poll.Pending=>fallback }
    }").expect_err("the future is destroyed at return");
    assert!(local.iter().any(|error| error.code() == Some("E312") && error.message().contains("local")), "{local:#?}");
    for index in ["0", "i"] {
        let consumer = format!("fn leak(mut items:List<FieldFuture>,cx:&mut Context,fallback:&Int,i:Int)->&Int {{
            match items[{index}].poll(cx) {{
                Poll.Ready(value)=>{{ items.remove({index}); value }}, Poll.Pending=>fallback,
            }}
        }}");
        let errors = check(&consumer).expect_err("the result still borrows the indexed element");
        let conflict = errors.iter().find(|error| error.code() == Some("E310") && error.message().contains("items"))
            .unwrap_or_else(|| panic!("{errors:#?}"));
        let source = format!("{provider}\n{consumer}");
        let removal = format!("items.remove({index})");
        for (label, expected) in [
            (&conflict.primary_labels()[0], removal.as_str()),
            (&conflict.secondary_labels()[0], "Poll.Ready(value)"),
        ] {
            let span = &label.span;
            let line = source.lines().nth(span.line - 1).unwrap();
            assert_eq!(&line[span.column - 1..span.end_column - 1], expected);
        }
    }
    let held = check("fn leak(mut items:List<FieldFuture>,cx:&mut Context,fallback:&Int)->&Int {
        let result=match items[0].poll(cx) { Poll.Ready(value)=>value, Poll.Pending=>fallback };
        items.remove(0); result
    }").expect_err("a result held beyond the match still borrows its future");
    assert!(held.iter().any(|error| error.code() == Some("E310") && error.message().contains("items")), "{held:#?}");
    let factory = "fn make_list()->List<FieldFuture> { let mut items:List<FieldFuture> = List.new();
        items.push(FieldFuture {value:73}); items }";
    check(&format!("{factory} fn read(cx:&mut Context)->Int {{
        match make_list()[0].poll(cx) {{ Poll.Ready(value)=>*value, Poll.Pending=>0 }}
    }}")).expect("read the field while its temporary container is live");
    let escaped = check(&format!("{factory} fn leak(cx:&mut Context,fallback:&Int)->&Int {{
        match make_list()[0].poll(cx) {{ Poll.Ready(value)=>value, Poll.Pending=>fallback }}
    }}")).expect_err("a temporary container cannot outlive the call returning its field");
    assert!(escaped.iter().any(|error| error.code() == Some("E312")), "{escaped:#?}");
    let saved = check(&format!("{factory} fn read(cx:&mut Context)->Int {{
        let saved=make_list()[0].poll(cx);
        match saved {{ Poll.Ready(value)=>*value, Poll.Pending=>0 }}
    }}")).expect_err("the saved result outlives the temporary in its initializer");
    assert!(saved.iter().any(|error| error.code() == Some("E312")), "{saved:#?}");
    let array = check("fn make_array()->[FieldFuture;1] { [FieldFuture {value:73}] }
        fn leak(cx:&mut Context,fallback:&Int)->&Int {
            match make_array()[0].poll(cx) {Poll.Ready(v)=>v,Poll.Pending=>fallback}
        }").expect_err("a fixed array owns its temporary element too");
    assert!(array.iter().any(|error| error.code() == Some("E312")), "{array:#?}");
    check("fn forward(xs:&mut List<FieldFuture>)->&mut List<FieldFuture> {xs}
        fn read(xs:&mut List<FieldFuture>,cx:&mut Context,fallback:&Int)->&Int {
            match forward(xs)[0].poll(cx) {Poll.Ready(v)=>v,Poll.Pending=>fallback}
        }").expect("a computed borrow retains its caller-owned container");
    for expression in [
        "current[{ current=replacement; 0 }].poll(cx)",
        "current[0].poll({ current=replacement; cx })",
    ] {
        let code = format!("{factory} fn leak(replacement:&mut List<FieldFuture>,cx:&mut Context,fallback:&Int)->&Int {{
            let mut local=make_list(); let mut current=&mut local;
            match {expression} {{ Poll.Ready(v)=>v,Poll.Pending=>fallback }}
        }}");
        let errors = check(&code).expect_err("replacing a binding cannot extend an earlier element loan");
        assert!(errors.iter().any(|error| matches!(error.code(), Some("E310" | "E312"))
            || error.message().contains("original carrier")), "{expression}: {errors:#?}");
    }
    // Negative control: a Future whose poll actually writes a reference to self into `cx`
    // must still be rejected (E312) when polled on a local owned list.
    let mutating_poll = check("mount core.async.waker.Waker;
        type HijackFuture is { waker: Waker };
        implement Future for HijackFuture {
            type Output = Int;
            fn poll(&mut self, cx: &mut Context) -> Poll<Int> {
                *cx = Context.from_waker(&self.waker);
                Poll.Ready(0)
            }
        }
        fn hijack(mut items: List<HijackFuture>, cx: &mut Context, i: Int) -> Int {
            match items[i].poll(cx) { Poll.Ready(v) => v, Poll.Pending => 0 }
        }").expect_err("a poll that writes &self into cx must be rejected");
    assert!(mutating_poll.iter().any(|error| error.code() == Some("E312")), "{mutating_poll:#?}");
}

#[test]
fn propagated_success_preserves_the_ownership_of_its_payload() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let check = |body: &str| {
        let source = format!("module loan_probe; mount core.{{Maybe, Result, List}}; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        check_source_module(&mut phase.configured_checker(), "loan_probe", &module, &registry)
    };
    for legal in [
        "fn keep(r: Result<&Int, Int>) -> Result<&Int, Int> { Result.Ok(r?) }",
        "fn consume() -> Result<Int, Int> { let local = 7;
            let r: Result<&Int, Int> = Result.Ok(&local); Result.Ok(*(r?)) }",
        "fn collect<T>(r: Result<T, Int>) -> Result<List<T>, Int> {
            let mut out: List<T> = List.new(); out.push(r?); Result.Ok(out) }",
        "fn collect<T>(r: Maybe<T>) -> Maybe<List<T>> {
            let mut out: List<T> = List.new(); out.push(r?); Maybe.Some(out) }",
    ] {
        check(legal).unwrap_or_else(|errors| panic!("{legal}: {errors:#?}"));
    }
    for escaping in [
        "fn leak() -> Result<&Int, Int> { let local = 7;
            let r: Result<&Int, Int> = Result.Ok(&local); Result.Ok(r?) }",
        "fn leak() -> Result<&Int, Int> { let local = 7;
            let r: Result<&Int, Int> = Result.Ok(&local); Result.Ok(((r?))) }",
        "fn leak() -> Maybe<Maybe<&Int>> { let local = 7;
            let r: Maybe<Maybe<&Int>> = Maybe.Some(Maybe.Some(&local)); Maybe.Some(r?) }",
    ] {
        let errors = check(escaping).expect_err(escaping);
        assert!(errors.iter().any(|error| error.code() == Some("E312")
            && error.message().contains("local")), "{escaping}: {errors:#?}");
    }
}

#[test]
fn propagated_residual_keeps_loans_until_its_actual_destination() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    for (escapes, body) in [
        (false, "fn keep(source: &Int) -> Result<Int, &Int> { let r: Result<Int, &Int> = Result.Err(source); Result.Ok(r?) }"),
        (false, "fn consume() -> Int { let local = 7; let r: Result<Int, &Int> = Result.Err(&local);
            let held: Result<Int, &Int> = try { r? }; match held { Result.Ok(v) => v, Result.Err(e) => *e } }"),
        (false, "fn consume() -> Int { let local = 7; let r: Result<Int, &Int> = Result.Err(&local);
            try { r? } recover |e| { *e } }"),
        (false, "fn keep(source: &Int) -> &Int { let local = 7; let r: Result<Int, &Int> = Result.Err(&local);
            try { r?; source } recover |e| { let value = *e; source } }"),
        (false, "fn keep(source: &Int, r: Result<Int, Int>) -> &Int {
            try { r?; source } recover { ref e => { let value = *e; source } } }"),
        (true, "fn leak(source: &Int, r: Result<Int, Int>) -> &Int {
            try { r?; source } recover { ref e => e } }"),
        (true, "fn leak() -> Result<Int, &Int> { let local = 7; let r: Result<Int, &Int> = Result.Err(&local); Result.Ok(r?) }"),
        (true, "fn leak() -> Result<Int, &Int> { let local = 7; let r: Result<Int, &Int> = Result.Err(&local);
            let held: Result<Int, &Int> = try { r? }; held }"),
        (true, "fn leak() -> Result<Int, &Int> { let caught: Result<Int, &Int> = try {
            let local = 7; let r: Result<Int, &Int> = Result.Err(&local); r? }; caught }"),
        (true, "fn leak(source: &Int) -> &Int { let local = 7; let r: Result<Int, &Int> = Result.Err(&local);
            try { r?; source } recover |e| { e } }"),
    ] {
        let source = format!("module loan_probe; mount core.base.result.Result; {body}");
        let module = Parser::new(&source).parse_module().unwrap();
        let result = check_source_module(&mut phase.configured_checker(), "loan_probe", &module, &registry);
        if escapes {
            let errors = result.expect_err("propagated reference outlived its storage");
            assert!(errors.iter().any(|error| error.code() == Some("E312")
                && (error.message().contains("local") || error.message().contains("temporary match subject"))), "{body}: {errors:#?}");
        } else {
            result.unwrap_or_else(|errors| panic!("{body}: {errors:#?}"));
        }
    }
}

#[test]
fn checked_static_protocol_calls_preserve_owned_inputs_and_refuse_borrowed_results() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let header = "module collector; mount core.{Result, List, Text}; mount core.encoding.json.JsonValue;";
    for (accepted, source) in [
        (true, "type Factory<T> is protocol { fn read(value: JsonValue, path: Text) -> Result<T, Int>; };
            fn collect<T: Factory<T>>(v: JsonValue) -> Result<List<T>, Int> {
                let mut out: List<T> = List.new(); out.push(T.read(v, \"\")?); Result.Ok(out) }"),
        (true, "type Factory<T> is protocol { fn make(value: Int) -> T; };
            fn collect<T: Factory<T>>() -> List<T> { let mut out: List<T> = List.new(); out.push(T.make(7)); out }"),
        (false, "type Factory<T> is protocol { fn make(value: &Int) -> T; };
            fn leak<T: Factory<T>>() -> List<T> { let local=7; let mut out: List<T> =List.new(); out.push(T.make(&local)); out }"),
        (false, "type Factory<T> is protocol { fn make(value: List<&Int>) -> T; };
            fn leak<T: Factory<T>>() -> List<T> { let local=7; let mut refs: List<&Int> =List.new(); refs.push(&local);
                let mut out: List<T> =List.new(); out.push(T.make(refs)); out }"),
        (false, "context Hidden { fn get() -> Int; }
            type Factory<T> is protocol { fn make() -> T using [Hidden]; };
            fn try_collect<T: Factory<T>>() -> List<T> using [Hidden] {
                let mut out: List<T> = List.new(); out.push(T.make()); out }"),
    ] {
        let module = Parser::new(&format!("{header} {source}")).parse_module().unwrap();
        let result = check_source_module(&mut phase.configured_checker(), "collector", &module, &registry);
        if accepted {
            result.unwrap_or_else(|errors| panic!("{source}: {errors:#?}"));
        } else {
            let errors = result.expect_err(source);
            assert!(errors.iter().any(|error| error.code() == Some("E312")), "{source}: {errors:#?}");
        }
    }
}

#[test]
fn actual_stdlib_value_and_callable_origins_preserve_source_admission() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let mut failures = List::new();
    for owner in [
        "core.action.monads.exception",
        "core.async.diagnostics",
        "core.async.waker",
        "core.base.glob",
        "core.base.ordering",
        "core.database.sqlite.native.concurrency.pool",
        "core.database.sqlite.native.integrity.error",
        "core.database.sqlite.native.iter.cursor",
        "core.database.sqlite.native.opcode_catalog.error_codes",
        "core.encoding.base64",
        "core.encoding.der",
        "core.encoding.hex",
        "core.encoding.varint",
        "core.math.bits",
        "core.math.checked",
        "core.mem.cap_audit",
        "core.metrics.registry",
        "core.net.h3.qpack.huffman",
        "core.net.h3.qpack.instructions",
        "core.net.h3.qpack.integer",
        "core.net.quic.stream_sm.send",
        "core.net.tls13.cert_compress",
        "core.net.tls13.record.plaintext",
        "core.security.aead.aes_gcm",
        "core.security.ecc.x25519",
        "core.shell.signal",
        "core.sys.init",
        // Preserve the source-admission improvements from the same campaign.
        "core.action.monads.pure",
        "core.action.monads.quantum",
        "core.collections.consistent_hash",
        "core.intrinsics.bitwise",
        "core.runtime.config",
        "core.security.labels",
        // Pin all 12 stdlib modules closed to unblock full stdlib precompilation.
        "core.async.channel",
        "core.async.executor",
        "core.async.nursery",
        "core.base.iterator",
        "core.base.primitives",
        "core.collections.btree",
        "core.collections.list",
        "core.collections.map",
        "core.collections.set",
        "core.intrinsics.atomic",
        "core.math.cubical",
        "core.math.frameworks.registry",
        "core.math.hott",
        "core.math.logic",
        "core.shell.transducer",
        "core.term.app",
        "core.term.app.app",
        "core.term.app.command",
        "core.term.app.subscription",
        // Pin the final 10 stdlib modules closed for full 2575-module precompilation.
        "core.action.monads.io",
        "core.action.monads.reader",
        "core.action.monads.state",
        "core.async.task",
        "core.base.memory",
        "core.database.sqlite.native.l7_api.database",
        "core.runtime.env",
        "core.runtime.recovery",
        "core.runtime.spawn",
        "core.shell.pipeline",
        "core.shell.stream",
    ] {
        let module = registry.read().get_by_path(owner)
            .unwrap_or_else(|| panic!("missing actual source module {owner}"))
            .ast.clone();
        if let Err(errors) = check_source_types(
            &mut phase.configured_checker(), owner, &module, &registry,
            |error| error.to_diagnostic_with_span(Some(|span| session.convert_span(span))),
        ) {
            failures.push((Text::from(owner), errors));
        }
    }
    assert!(failures.is_empty(), "actual source admission: {failures:#?}");
}

#[test]
fn formatter_writes_preserve_the_output_buffer_loan() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let fixture = include_str!("../../../../core-tests/text/format/unit_test.vr");
    let mut module = Parser::new(fixture).parse_module().unwrap();
    let mut selected = 0;
    module.items.retain(|item| match &item.kind {
        verum_ast::ItemKind::Function(f) => {
            let keep = f.name.as_str() == "test_radix_prefix_survives_zero_and_signed_minimum";
            if keep { selected += 1; }
            keep
        }
        _ => true,
    });
    assert_eq!(selected, 1);
    check_source_module(&mut phase.configured_checker(), "format_unit_tests", &module, &registry)
        .unwrap_or_else(|errors| panic!("format fixture: {errors:#?}"));
    let source = r#"module formatter_loan; mount core.base.protocols.{Formatter,FormatSpec};
        fn render()->Text {
            let mut text=Text.from("λ:");
            { let mut f=Formatter.with_spec(&mut text,FormatSpec.new());
              let _=f.write_int(0); let _=f.width(); }
            text
        }"#;
    let module = Parser::new(source).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "formatter_loan", &module, &registry)
        .unwrap_or_else(|errors| panic!("formatter read after write: {errors:#?}"));
}

#[test]
fn sorting_text_keys_uses_the_source_comparison_contract() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let source = r#"module sort_keys;
        mount core.collections.list.List;
        mount core.net.weft.metrics_otlp.OtlpHistogramSnapshot;
        fn order_counters(mut entries: List<(Text, Int)>) {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
        }
        fn order_histograms(mut entries: List<(Text, OtlpHistogramSnapshot)>) {
            entries.sort_by(|left, right| left.0.cmp(&right.0));
        }"#;
    let module = Parser::new(source).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "sort_keys", &module, &registry)
        .unwrap_or_else(|errors| panic!("{errors:#?}"));
}

#[test]
fn field_write_through_a_dhe_pool_preserves_the_disjoint_config_loan() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let source = r#"module handshake_client;
        mount core.net.tls13.handshake.dhe_pool.DhePool;
        mount core.net.tls13.named_group.NamedGroup;
        type Config is { pool: Heap<dyn DhePool>, setting: &Int };
        type State is { config: Config };
        fn after_key(mut state: State, group: NamedGroup) -> &Int {
            let key = state.config.pool.take(group);
            state.config.setting
        }"#;
    let module = Parser::new(source).parse_module().unwrap();
    check_source_module(&mut phase.configured_checker(), "handshake_client", &module, &registry)
        .unwrap_or_else(|errors| panic!("DhePool.take: {errors:#?}"));
}

#[test]
fn stdlib_admission_negative_controls_preserve_soundness() {
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);

    // 1. `core.shell.transducer.flat_mapping`: accepts owned List<B>, rejects local &Int escape (E312).
    let flat_map_ok = r#"module fm_ok;
        mount core.collections.list.List;
        mount core.shell.transducer.{flat_mapping, transduce_list};
        fn run(xs: List<Int>) -> List<Int> {
            transduce_list(xs, flat_mapping(|x: Int| [x, x + 1]))
        }"#;
    check_source_module(&mut phase.configured_checker(), "fm_ok", &Parser::new(flat_map_ok).parse_module().unwrap(), &registry)
        .unwrap_or_else(|errors| panic!("flat_mapping owned failed: {errors:#?}"));

    let flat_map_leak = r#"module fm_leak;
        mount core.collections.list.List;
        mount core.shell.transducer.{flat_mapping, transduce_list};
        fn leak(xs: List<Int>) -> List<&Int> {
            let local = 7;
            transduce_list(xs, flat_mapping(|_x: Int| [&local]))
        }"#;
    let err = check_source_module(&mut phase.configured_checker(), "fm_leak", &Parser::new(flat_map_leak).parse_module().unwrap(), &registry)
        .expect_err("flat_mapping leaking &local must be rejected");
    assert!(err.iter().any(|d| d.code() == Some("E312")), "expected E312: {err:#?}");

    // 2. `Transducer.compose2`: accepts owned pipelines, rejects escaping &local (E312).
    let compose_ok = r#"module comp_ok;
        mount core.collections.list.List;
        mount core.base.iterator.Transducer;
        mount core.shell.transducer.transduce_list;
        fn run(xs: List<Int>) -> List<Int> {
            let t = Transducer.compose2(Transducer.map(|x: Int| x + 1), Transducer.map(|x: Int| x * 2));
            transduce_list(xs, t)
        }"#;
    check_source_module(&mut phase.configured_checker(), "comp_ok", &Parser::new(compose_ok).parse_module().unwrap(), &registry)
        .unwrap_or_else(|errors| panic!("compose2 owned failed: {errors:#?}"));

    let compose_leak = r#"module comp_leak;
        mount core.collections.list.List;
        mount core.base.iterator.Transducer;
        mount core.shell.transducer.transduce_list;
        fn leak(xs: List<Int>) -> List<&Int> {
            let local = 9;
            let t = Transducer.compose2(Transducer.map(|x: Int| x + 1), Transducer.map(|_x: Int| &local));
            transduce_list(xs, t)
        }"#;
    let err = check_source_module(&mut phase.configured_checker(), "comp_leak", &Parser::new(compose_leak).parse_module().unwrap(), &registry)
        .expect_err("compose2 leaking &local must be rejected");
    assert!(err.iter().any(|d| d.code() == Some("E312")), "expected E312: {err:#?}");

    // 3. `storage_cleanup` on Heap<T>, Shared<T>, Weak<T> under synchronous `fn` bound:
    //    - Accepts dropping Heap<Int>, Shared<Int>, Weak<AsyncDrop> (Weak::drop never drops T)
    //    - Rejects dropping Heap<AsyncDrop>, Shared<AsyncDrop>, Heap<dyn Runner>, generic Heap<T>
    let cleanup_header = r#"module cleanup_check;
        mount core.base.memory.{Heap, Shared, Weak};
        mount core.base.protocols.Drop;
        async fn pause() {}
        type AsyncDrop is { id: Int };
        implement Drop for AsyncDrop {
            fn drop(&mut self) { pause(); }
        }
        type Runner is protocol { fn run(&self) -> Int; };
    "#;
    for (accepted, body) in [
        (true, "fn ok_heap(h: Heap<Int>) { let _ = h; } fn check() -> fn(Heap<Int>) { ok_heap }"),
        (true, "fn ok_shared(s: Shared<Int>) { let _ = s; } fn check() -> fn(Shared<Int>) { ok_shared }"),
        (true, "fn ok_weak(w: Weak<AsyncDrop>) { let _ = w; } fn check() -> fn(Weak<AsyncDrop>) { ok_weak }"),
        (false, "fn bad_heap(h: Heap<AsyncDrop>) { let _ = h; } fn check() -> fn(Heap<AsyncDrop>) { bad_heap }"),
        (false, "fn bad_shared(s: Shared<AsyncDrop>) { let _ = s; } fn check() -> fn(Shared<AsyncDrop>) { bad_shared }"),
        (false, "fn bad_dyn(h: Heap<dyn Runner>) { let _ = h; } fn check() -> fn(Heap<dyn Runner>) { bad_dyn }"),
        (false, "fn bad_generic<T>(h: Heap<T>) { let _ = h; } fn check<T>() -> fn(Heap<T>) { bad_generic }"),
    ] {
        let src = format!("{cleanup_header}\n{body}");
        let module = Parser::new(&src).parse_module().unwrap();
        let res = check_source_module(&mut phase.configured_checker(), "cleanup_check", &module, &registry);
        if accepted {
            res.unwrap_or_else(|errors| panic!("expected sync cleanup acceptance for `{body}`: {errors:#?}"));
        } else {
            let errors = res.expect_err(&format!("expected sync cleanup rejection for `{body}`"));
            assert!(errors.iter().any(|d| d.code() == Some("E400")), "expected E400 for `{body}`: {errors:#?}");
        }
    }

    // 4. `core.action.monads.io.io_unit`: accepts owned Clone values inside reusable `move` closure,
    //    but STILL rejects a cloned payload containing a short local borrow (E312), AND still rejects
    //    an unscoped `&self` method called on a `move`-captured local slot (E312).
    let io_ok = r#"module io_ok;
        mount core.action.monads.io.{Io, io_unit};
        fn make(x: Int) -> Io<Int> { io_unit(x) }"#;
    check_source_module(&mut phase.configured_checker(), "io_ok", &Parser::new(io_ok).parse_module().unwrap(), &registry)
        .unwrap_or_else(|errors| panic!("io_unit owned failed: {errors:#?}"));

    let io_payload_leak = r#"module io_leak;
        mount core.base.protocols.Clone;
        mount core.action.monads.io.{Io, io_unit};
        type RefBox is { ptr: &Int };
        implement Clone for RefBox {
            fn clone(&self) -> RefBox { RefBox { ptr: self.ptr } }
        }
        fn leak() -> Io<RefBox> {
            let local = 42;
            io_unit(RefBox { ptr: &local })
        }"#;
    let err = check_source_module(&mut phase.configured_checker(), "io_leak", &Parser::new(io_payload_leak).parse_module().unwrap(), &registry)
        .expect_err("io_unit cloning a local-borrowing payload must be rejected");
    assert!(err.iter().any(|d| d.code() == Some("E312")), "expected E312: {err:#?}");

    // 5. Qualified constructor `Wrap.Item(*r)` inside `match` preserves short-borrow rejection (E312).
    let qual_ctor_leak = r#"module qual_ctor_leak;
        type Wrap is Empty | Item(&Int);
        fn leak() -> Wrap {
            let local = 11;
            let w = Wrap.Item(&local);
            match &w {
                Empty => Wrap.Empty,
                Item(r) => Wrap.Item(*r),
            }
        }"#;
    let err = check_source_module(&mut phase.configured_checker(), "qual_ctor_leak", &Parser::new(qual_ctor_leak).parse_module().unwrap(), &registry)
        .expect_err("qualified constructor dereferencing a local borrow must be rejected");
    assert!(err.iter().any(|d| d.code() == Some("E312")), "expected E312: {err:#?}");
}

#[test]
#[ignore = "on-demand stdlib owner audit via VERUM_CHECK_OWNERS"]
fn check_requested_stdlib_owners() {
    if std::env::var("VERUM_TRACE_CALLABLE").is_ok() {
        let _ = tracing_subscriber::fmt()
            .with_env_filter("verum_types::callable_contract=debug")
            .with_test_writer()
            .try_init();
    }
    let raw = std::env::var("VERUM_CHECK_OWNERS").unwrap_or_default();
    let owners: List<&str> = raw.split(',').map(str::trim).filter(|s| !s.is_empty()).collect();
    assert!(!owners.is_empty(), "set VERUM_CHECK_OWNERS=core.foo,core.bar");
    let session = crate::Session::new(crate::options::CompilerOptions::default());
    let (registry, phase) = release_stdlib_graph(&session);
    let mut failed = 0usize;
    for owner in owners {
        let module = registry.read().get_by_path(owner)
            .unwrap_or_else(|| panic!("missing actual source module {owner}"))
            .ast.clone();
        match check_source_types(
            &mut phase.configured_checker(), owner, &module, &registry,
            |error| error.to_diagnostic_with_span(Some(|span| session.convert_span(span))),
        ) {
            Ok(()) => println!("OWNER {owner}: OK"),
            Err(errors) => {
                failed += 1;
                println!("OWNER {owner}: FAIL ({} errors)", errors.len());
                for diag in errors.iter().take(25) {
                    let code = diag.code().unwrap_or("?");
                    let loc = diag.primary_labels().first()
                        .map(|l| format!("{}:{}:{}", l.span.file, l.span.line, l.span.column))
                        .unwrap_or_else(|| "<no-span>".to_string());
                    println!("  [{code}] {loc}: {}", diag.message());
                }
            }
        }
    }
    assert_eq!(failed, 0, "{failed} requested stdlib owners failed");
}
