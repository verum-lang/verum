//! Aggregate return origins must distinguish copied payloads from borrowed storage.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;

#[test]
fn nested_move_closures_copy_the_callable_and_preserve_its_referents() {
    let nested = "
        fn nested<F: fn(Int) -> Bool>(pred: F) -> async fn() -> async fn(Int) -> Bool {
            move || { move |x: Int| -> Bool { pred(x) } }
        }";
    let external = diagnostics(nested, "
        fn make(base: &Int) -> async fn() -> async fn(Int) -> Bool {
            nested(move |x: Int| x == *base)
        }");
    assert!(external.is_empty(), "{external:?}");

    for (source, name) in [
        ("fn short() -> async fn() -> async fn(Int) -> Bool {
              let local = 73; let saved = &local; nested(move |x: Int| x == *saved)
          }", "local"),
        ("fn address<F: fn(Int) -> Bool>(pred: F) -> async fn() -> async fn() -> &F {
              move || { move || -> &F { &pred } }
          }", "pred"),
        ("fn unknown<F: fn(Int) -> &Int>(callback: F) -> async fn() -> async fn(Int) -> &Int {
              move || { move |x: Int| -> &Int { callback(x) } }
          }", "callback"),
    ] {
        let errors = diagnostics(nested, source);
        assert!(
            errors.iter().any(|error| error.contains(&format!("`{name}` does not live long enough"))),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn scoped_field_copy_preserves_the_loan_in_an_owned_capture() {
    let declarations = r#"
        type Holder is { payload: &Int, number: Int };
        type Answer is { value: &Int };
        fn read(@noescape input: &Holder) -> Answer { Answer { value: input.payload } }
    "#;
    let valid = diagnostics(declarations,
        "fn make(owner: Holder) -> fn() -> Answer { move || read(&owner) }");
    assert!(valid.is_empty(), "{valid:?}");
    let borrowed_slot = diagnostics(declarations,
        "fn make(owner: Holder) -> fn() -> Answer { move || Answer { value: &owner.number } }");
    assert!(borrowed_slot.iter().any(|error| error.contains("does not live long enough")),
        "{borrowed_slot:?}");
    let short_payload = diagnostics(declarations,
        "fn make() -> Answer { let n = 3; let owner = Holder { payload: &n, number: 2 }; read(&owner) }");
    assert!(short_payload.iter().any(|error| error.contains("does not live long enough")),
        "{short_payload:?}");
    let writable = diagnostics(
        "type Holder is { payload: &mut Int }; type Answer is { value: &mut Int };
         fn read(@noescape input: &Holder) -> Answer { Answer { value: input.payload } }",
        "fn make(owner: Holder) -> fn() -> Answer { move || read(&owner) }",
    );
    assert!(writable.iter().any(|error| error.contains("does not live long enough")),
        "{writable:?}");
}

#[test]
fn returned_callables_keep_the_selected_field_and_the_actual_referent() {
    let declarations = "
        type Action<R,A> is { run:fn(R)->A };
        type Frame is { number:Int };
        implement Frame { fn loan(&self,n:Int)->&Int {&self.number} }
        fn capture<R,A>(action:Action<R,A>)->Action<R,A> {
            Action {run:move |n:R| -> A {(action.run)(n)}}
        }
        fn relay<R,A>(operation:Action<R,A>)->Action<R,A> {capture(operation)}
        fn relay_again<R,A>(operation:Action<R,A>)->Action<R,A> {relay(operation)}
    ";
    for maker in ["capture", "relay", "relay_again"] {
        let safe = diagnostics(declarations,&format!("
            fn scalar()->Int {{
                let action:Action<Int,Int> = Action{{run:|n:Int|->Int {{n+4}}}};
                let wrapped={maker}(action); (wrapped.run)(69)
            }}
            fn read()->Int {{
                let local=73; let copied=&local;
                let action:Action<Int,&Int> = Action{{run:move |n:Int|->&Int {{copied}}}};
                let wrapped={maker}(action); *(wrapped.run)(9)
            }}"));
        assert!(safe.is_empty(),"{maker}: {safe:?}");
        for invalid in [
            "let frame=Frame{number:8}; let wrapped=MAKE(Action{run:frame.loan}); (wrapped.run)(9)",
            "let local=9; let copied=&local; let wrapped=MAKE(Action{run:move |n:Int|->&Int {copied}}); (wrapped.run)(9)",
        ] {
            let errors=diagnostics(declarations,&format!("fn escape()->&Int {{ {} }}",invalid.replace("MAKE",maker)));
            assert!(errors.iter().any(|e|e.contains("does not live long enough") || e.contains("captured storage")),"{maker}: {errors:?}");
        }
    }
}

#[test]
fn invoking_two_callbacks_checks_the_shared_copy_of_their_argument() {
    let declarations = r#"
        type Action<R, A> is { run: async fn(R) -> A };
        type Duplicate is protocol { fn duplicate(&self) -> Self; };
        type Reading is { number: Int };
        implement Duplicate for Reading {
            fn duplicate(&self) -> Self { Reading { number: self.number } }
        }
        implement Duplicate for Payload {
            fn duplicate(&self) -> Self { Payload { ptr: &self.marker, marker: self.marker } }
        }
        fn compose<R: Duplicate, A, B>(first: Action<R, A>, next: fn(A) -> Action<R, B>)
                -> Action<R, B> {
            Action { run: move |input: R| -> B {
                let a: A = (first.run)(input.duplicate());
                let second: Action<R, B> = next(a);
                (second.run)(input)
            } }
        }
    "#;
    let accepted = diagnostics(declarations, r#"
        fn add(first: Int) -> Action<Reading, Int> {
            Action { run: move |input: Reading| -> Int { first + input.number } }
        }
        fn read(input: Reading) -> Int {
            let first: Action<Reading, Int> = Action { run: |r: Reading| -> Int { r.number } };
            let combined = compose(first, add);
            (combined.run)(input)
        }
    "#);
    assert!(accepted.is_empty(), "{accepted:?}");

    let rejected = diagnostics(declarations, r#"
        fn add(first: Int) -> Action<Payload, Int> {
            Action { run: move |input: Payload| -> Int { first + *input.ptr } }
        }
        fn read(input: Payload) -> Int {
            let first: Action<Payload, Int> = Action { run: |p: Payload| -> Int { *p.ptr } };
            let combined = compose(first, add);
            (combined.run)(input)
        }
    "#);
    assert!(
        rejected.iter().any(|e| e.contains("independent of its captured storage")),
        "{rejected:?}",
    );
}

#[test]
fn wrapping_a_callback_preserves_the_shared_reference_it_captured_from_its_caller() {
    let wrapper = "
        fn carried(input:&Int)->fn(Int)->&Int {
            let first:fn(Int)->&Int = move |unused:Int|->&Int {input};
            let again:fn(Int)->&Int = first;
            move |n:Int|->&Int {again(n)}
        }";
    let legal = diagnostics(wrapper,
        "fn read(input:&Int)->Int { let f=carried(input); *f(3) }");
    assert!(legal.is_empty(), "{legal:?}");
    for source in [
        "fn bad()->&Int { let local=9; let f=carried(&local); f(3) }",
        "fn bad(input:&mut Int)->fn(Int)->&mut Int {
            let first:fn(Int)->&mut Int = move |unused:Int|->&mut Int {input};
            move |n:Int|->&mut Int {first(n)}
        }",
        "fn bad(input:&Int)->fn(Int)->&Int {
            let mut first:fn(Int)->&Int = move |unused:Int|->&Int {input};
            let local=Payload{ptr:input,marker:9};
            first=move |unused:Int|->&Int {&local.marker};
            move |n:Int|->&Int {first(n)}
        }",
    ] {
        let errors = diagnostics(wrapper, source);
        assert!(errors.iter().any(|e| e.contains("does not live long enough")), "{errors:?}");
    }
}

#[test]
fn invoking_a_bound_method_keeps_its_owned_receiver_alive_for_the_returned_reference() {
    let declarations = "
        type Frame is { value:Int };
        type Operation is { run:fn()->&Int };
        type PairOps is { first:fn()->&Int, second:fn()->&Int };
        implement Frame { fn read(&self)->&Int { &self.value } }
        implement Payload { fn saved(&self)->&Int { self.ptr } }
    ";
    for valid in [
        "fn use_local()->Int { let owner=Frame{value:31}; let read=owner.read; *read() }",
        "fn outside(owner:&Frame)->&Int { let read=owner.read; let alias=read; alias() }",
        "fn keep_operation()->fn()->&Int { let owner=Frame{value:31}; owner.read }",
        "fn saved(input:&Int)->&Int { let owner=Payload{ptr:input,marker:31}; let read=owner.saved; read() }",
        "fn stored(input:&Int)->&Int { let op=Operation{run:move || -> &Int {input}}; (op.run)() }",
        "fn replaced(input:&Int)->&Int { let owner=Frame{value:31}; let mut op=Operation{run:owner.read};
            op.run=move || -> &Int {input}; (op.run)() }",
        "fn sibling(input:&Int)->&Int { let owner=Frame{value:31};
            let pair=PairOps{first:owner.read,second:move || -> &Int {input}}; (pair.second)() }",
        "fn in_order(input:&Int)->&Int { let owner=Frame{value:31}; let mut first:fn()->&Int=move || -> &Int {input};
            let pair=PairOps{first,second:{first=owner.read; first}}; (pair.first)() }",
    ] {
        let errors = diagnostics(declarations, valid);
        assert!(errors.is_empty(), "{valid}: {errors:?}");
    }
    for invalid in [
        "fn escaped()->&Int { let owner=Frame{value:31}; let read=owner.read; read() }",
        "fn escaped()->&Int { let owner=Frame{value:31}; let read=owner.read; let alias=read; alias() }",
        "fn escaped()->&Int { let owner=Frame{value:31}; let op=Operation{run:owner.read}; (op.run)() }",
        "fn escaped()->&Int { ((Frame{value:31}).read)() }",
        "fn escaped()->&Int { let owner=Frame{value:31}; let borrowed=&owner; let read=borrowed.read; read() }",
        "fn escaped()->&Int { let local=9; let owner=Payload{ptr:&local,marker:31}; let read=owner.saved; read() }",
        "fn escaped(input:&Int)->&Int { let owner=Frame{value:31}; let mut op=Operation{run:move || -> &Int {input}};
            op.run=owner.read; (op.run)() }",
        "fn escaped(input:&Int,flag:Bool)->&Int { let owner=Frame{value:31}; let mut op=Operation{run:move || -> &Int {input}};
            if flag { op.run=owner.read; } (op.run)() }",
        "fn escaped(input:&Int)->&Int { let owner=Frame{value:31};
            let pair=PairOps{first:owner.read,second:move || -> &Int {input}}; (pair.first)() }",
        "fn escaped(input:&Int)->&Int { let owner=Frame{value:31}; let mut first=owner.read;
            let pair=PairOps{first,second:{first=move || -> &Int {input}; first}}; (pair.first)() }",
    ] {
        let errors = diagnostics(declarations, invalid);
        assert!(errors.iter().any(|e| e.contains("does not live long enough")), "{invalid}: {errors:?}");
    }
}

#[test]
fn an_immediately_consumed_unwind_callback_can_transfer_an_external_mutable_reference() {
    let declarations = r#"
        type Site is { file: Text, line: Int, column: Int };
        type Maybe<T> is None | Some(T);
        type Packet is { message: Text, location: Maybe<Site> };
        type Result<T, E> is Ok(T) | Err(E);
        @intrinsic("catch_unwind")
        fn protect<T>(operation: fn() -> T) -> Result<T, Packet>;
        @intrinsic("catch_unwind")
        fn guarded<T>(operation: fn() -> T) -> Result<T, Packet> requires true;
        fn call_again<T>(operation: fn() -> T) -> T { operation() }
    "#;
    let accepted = diagnostics(declarations,
        "fn from_caller(input:&mut Int)->Result<&mut Int,Packet> { protect(move || input) }");
    assert!(accepted.is_empty(), "{accepted:?}");

    for (body, reason) in [
        ("fn local()->Result<&mut Int,Packet> { let mut n=3; let p=&mut n; protect(move || p) }",
         "does not live long enough"),
        ("fn cell(input:Text)->Result<&Text,Packet> { protect(move || &input) }",
         "does not live long enough"),
        ("fn nested(input:&mut Int)->Result<fn()->&mut Int,Packet> { protect(move || move || input) }",
         "does not live long enough"),
        ("fn repeated(input:&mut Int)->&mut Int { call_again(move || input) }",
         "does not live long enough"),
        ("fn guarded_capture(input:&mut Int)->Result<&mut Int,Packet> { guarded(move || input) }",
         "does not live long enough"),
        ("fn aliased(input:&mut Int)->Int { let held=protect(move || input); *input=8;
            match held { Result.Ok(value)=>*value, Result.Err(_)=>0 } }", "cannot borrow"),
    ] {
        let errors = diagnostics(declarations, body);
        assert!(errors.iter().any(|error| error.contains(reason)), "{body}: {errors:?}");
    }
}

fn diagnostics(declaration: &str, caller: &str) -> List<Text> {
    let source =
        format!("type Payload is {{ public ptr:&Int, public marker:Int }}; {declaration} {caller}");
    let module = FastParser::new()
        .parse_module_str(&source, FileId::new(1))
        .unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("probe");
    check_module(&mut checker, &module)
}

fn check_module(checker: &mut TypeChecker, module: &verum_ast::Module) -> List<Text> {
    let mut errors = checker.prepare_module_declarations(module);
    for item in &module.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| error.to_string().into())
        .collect()
}

#[test]
fn consuming_an_owner_preserves_the_loans_in_an_exchanged_variant() {
    let types = r#"
        type Stash<T> is Empty | Filled(T);
        type Selected<T> is Absent | Present(T);
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }
        implement<T> Stash<T> {
            fn take(&mut self)->Selected<T> {
                let empty:Stash<T> = Stash.Empty;
                match exchange(self,empty) {
                    Stash.Filled(value) => Selected.Present(value),
                    Stash.Empty => Selected.Absent,
                }
            }
            fn release(mut self)->Selected<T> { self.take() }
        }
    "#;
    let check = |caller: &str| imported_diagnostics([("consumer",
        format!("type Payload is {{public ptr:&Int, public marker:Int}}; {types} {caller}").into())]);
    let valid = check("fn collect(input:&Int)->Selected<Payload> {
        Stash.Filled(Payload{ptr:input,marker:4}).release()
    }");
    assert!(valid.is_empty(), "{valid:?}");
    let short = check("fn collect()->Selected<Payload> {
        let short=29; Stash.Filled(Payload{ptr:&short,marker:4}).release()
    }");
    assert!(short.iter().any(|e| e.contains("short") && e.contains("does not live long enough")), "{short:?}");
    let lent = check("implement<T> Stash<T> {
        fn lend(&mut self)->Selected<&Stash<T>> {
            let empty:Stash<T> = Stash.Empty;
            match exchange(self,empty) { _ => Selected.Present(&*self) }
        }
    }
    fn escape<T>(mut owned:Stash<T>)->Selected<&Stash<T>> { owned.lend() }");
    assert!(lent.iter().any(|e| e.contains("owned") && e.contains("does not live long enough")), "{lent:?}");
    let early = check("implement<T> Stash<T> {
        fn lend_early(&mut self)->Selected<&Stash<T>> {
            if true { return Selected.Present(&*self); }
            let empty:Stash<T> = Stash.Empty;
            match exchange(self,empty) { _ => Selected.Absent }
        }
    }
    fn escape<T>(mut owned:Stash<T>)->Selected<&Stash<T>> { owned.lend_early() }");
    assert!(early.iter().any(|e| e.contains("owned") && e.contains("does not live long enough")), "{early:?}");
}

fn imported_diagnostics<const N: usize>(sources: [(&str, Text); N]) -> List<Text> {
    use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
    let mut registry = ModuleRegistry::new();
    for (owner, source) in sources {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let module = FastParser::new().parse_module_str(&source, file).unwrap();
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&module, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, module, file, source);
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path("consumer").unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("consumer");
    checker.set_module_registry_direct(registry);
    check_module(&mut checker, &module.ast)
}

#[test]
fn copied_payload_return_does_not_borrow_the_local_container_or_lookup_key() {
    let errors = diagnostics(
        "fn selected(source:&Payload, key:&Int)->Payload { Payload {ptr:source.ptr,marker:source.marker} }",
        "fn receive(input:&Int)->Payload { let container=Payload{ptr:input,marker:2}; let key=3; selected(&container,&key) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn free_lookup_preserves_only_proved_input_loans_across_modules() {
    for (found, missing, accepted) in [
        ("&row.value", "&row.value", true),
        ("key", "&row.value", false),
        ("&row.value", "key", false),
    ] {
        let provider = format!("public type Row is {{ value:Text }};
            public fn lookup<'a>(row:&'a Row,key:&Text)->&'a Text {{
                if row.value == *key {{ return {found}; }}
                {missing}
            }}");
        let errors = imported_diagnostics([
            ("rows", provider.into()),
            ("consumer", "mount rows.{Row, lookup}; fn query(row:&Row)->&Text {
                let key = \"search\"; lookup(row, &key)
            }".into()),
        ]);
        if accepted {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(errors.iter().any(|e| e.contains("key") && e.contains("does not live long enough")),
                "{found} / {missing}: {errors:?}");
        }
    }
}

#[test]
fn indexed_borrows_keep_the_container_alive_across_module_boundaries() {
    let provider = "public type Row is { public value:Text };
        public type Rows is { public cells:[Row;2] };
        public type Hit is Miss | Found(&Text);
        public fn lookup(rows:&Rows,key:&Text)->Hit {
            let mut i=0;
            while i<2 {
                let row=&rows.cells[i];
                if &row.value==key {return Hit.Found(&row.value);}
                i=i+1;
            } Hit.Miss
        }";
    for (body, expired) in [
        ("fn query(rows:&Rows)->Hit { let key=\"one\"; lookup(rows,&key) }", None),
        ("fn query(key:&Text)->Hit { let rows=Rows{cells:[Row{value:\"one\"},Row{value:\"two\"}]}; lookup(&rows,key) }", Some("rows")),
    ] {
        let errors = imported_diagnostics([
            ("table", provider.into()),
            ("consumer", format!("mount table.{{Row,Rows,Hit,lookup}}; {body}").into()),
        ]);
        match expired {
            None => assert!(errors.is_empty(), "{errors:?}"),
            Some(name) => assert!(errors.iter().any(|e| e.contains(name) && e.contains("does not live long enough")), "{errors:?}"),
        }
    }
    for selection in ["if i==0 {return Hit.Found(key);}", "if i==1 {return Hit.Found(key);}"] {
        let errors = imported_diagnostics([
            ("table", provider.replace("let row=", &format!("{selection} let row=")).into()),
            ("consumer", "mount table.{Rows,Hit,lookup}; fn query(rows:&Rows)->Hit { let key=\"two\"; lookup(rows,&key) }".into()),
        ]);
        assert!(errors.iter().any(|e| e.contains("key") && e.contains("does not live long enough")), "{errors:?}");
    }
}

#[test]
fn shared_lookup_returns_only_the_inputs_reached_by_its_return_paths() {
    for (found, missing, accepted) in [
        ("&self.value", "&self.value", true),
        ("key", "&self.value", false),
        ("&self.value", "key", false),
    ] {
        let provider = format!("public type Row is {{ value:Text }};
            implement Row {{
                public fn lookup(&self,key:&Text)->&Text {{
                    if self.value == *key {{ return {found}; }}
                    {missing}
                }}
            }}");
        for (lookup, source) in [
            (r#"let value = row.lookup(&"search"); value"#, "<temporary value>"),
            (r#"let key = "search"; row.lookup(&key)"#, "key"),
        ] {
            let errors = imported_diagnostics([
                ("rows", provider.as_str().into()),
                ("consumer", format!("mount rows.Row; fn query(row:&Row)->&Text {{ {lookup} }}").into()),
            ]);
            if accepted {
                assert!(errors.is_empty(), "{found} / {missing}: {errors:?}");
            } else {
                assert!(errors.iter().any(|e| e.contains(source)
                    && e.contains("does not live long enough")), "{found} / {missing}: {errors:?}");
            }
        }
    }
}

#[test]
fn a_borrow_of_a_computed_receiver_expires_but_its_stored_referent_can_escape() {
    let declarations = r#"
        implement Payload {
            fn lend(&self)->&Int { &self.marker }
            fn forwarded(&self)->&Int { self.ptr }
            fn copied(&self)->Payload { Payload{ptr:self.ptr, marker:self.marker} }
        }
        fn make(input:&Int)->Payload { Payload{ptr:input, marker:17} }
        fn view(value:&Payload)->&Int { &value.marker }
    "#;
    for body in [
        "fn bad(input:&Int)->&Int { make(input).lend() }",
        "fn bad(input:&Int)->&Int { &make(input).marker }",
        "fn bad(input:&Int)->&Int { view(&make(input)) }",
        "fn bad(input:&Int)->&Int { view(make(input)) }",
        "fn bad(owner:&Payload)->&Int { owner.copied().lend() }",
        "fn bad(input:&Int)->&Int { let p=make(input).lend(); p }",
        "fn bad(input:&Int)->&Int { let owner=make(input); owner.lend() }",
        "fn bad(input:&Int, flag:Bool)->&Int { if flag { make(input).lend() } else { input } }",
        "fn bad(input:&Int)->Payload { Payload{ptr:make(input).lend(), marker:0} }",
        "fn bad()->&Int { let local=11; make(&local).forwarded() }",
    ] {
        let errors = diagnostics(declarations, body);
        assert!(errors.iter().any(|error| error.contains("does not live long enough")), "{body}: {errors:?}");
    }
    for body in [
        "fn read(input:&Int)->Int { *make(input).lend() }",
        "fn stable(input:&Payload)->&Int { input.lend() }",
        "fn stored(input:&Int)->&Int { make(input).forwarded() }",
        "fn stored(input:&Int)->&Int { make(input).ptr }",
        "fn stored(owner:&Payload)->&Int { owner.copied().forwarded() }",
        "fn read(input:&Int)->Int { *view(&make(input)) }",
    ] {
        let errors = diagnostics(declarations, body);
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
}

#[test]
fn a_typed_exchange_returns_the_previous_slots_contents() {
    let declarations = r#"
        type Holder<T> is { public value:T, public marker:Int };
        fn exchange<T>(slot:&mut T, replacement:T)->T { @intrinsic("replace",slot,replacement) }
        fn forward<T>(replacement:T, slot:&mut T)->T { exchange(slot,replacement) }
    "#;
    for operation in ["exchange(&mut stored.value,replacement)", "forward(replacement,&mut stored.value)"] {
        let generic = format!("fn extract<T>(mut stored:Holder<T>, replacement:T)->T {{ {operation} }}");
        let errors = diagnostics(declarations, &generic);
        assert!(errors.is_empty(), "{generic}: {errors:?}");
        let caller = format!("fn extract(input:&Int,replacement:&Int)->&Int {{
            let mut stored=Holder{{value:input,marker:3}}; {operation}
        }}");
        let errors = diagnostics(declarations, &caller);
        assert!(errors.is_empty(), "{caller}: {errors:?}");
        let caller = format!("fn escape(replacement:&Int)->&Int {{
            let local=4; let mut stored=Holder{{value:&local,marker:3}}; {operation}
        }}");
        let errors = diagnostics(declarations, &caller);
        assert!(errors.iter().any(|error| error.contains("local")
            && error.contains("does not live long enough")), "{caller}: {errors:?}");
    }
}

const EXCHANGING_CELL: &str = r#"
        type Cell<T> is Vacant | Occupied(T);
        fn exchange<T>(slot:&mut T, replacement:T)->T { @intrinsic("replace",slot,replacement) }
        implement<T> Cell<T> {
            fn take(&mut self)->Cell<T> { exchange(self,Cell.Vacant) }
        }
    "#;

#[test]
fn exchanging_an_exclusive_records_only_field_preserves_its_existing_loans() {
    let record = "type Slot is { entry: Cell<&Int> };";
    let positive = "fn extract(slot: &mut Slot) -> Cell<&Int> {
        let previous = exchange(&mut slot.entry, Cell.Vacant);
        slot.entry = Cell.Vacant;
        previous
    }";
    let result = imported_diagnostics([("consumer", format!("{EXCHANGING_CELL} {record} {positive}").into())]);
    assert!(result.is_empty(), "{result:?}");

    for (declarations, source, shorter) in [
        (record, "fn escape(slot: &mut Slot) -> Cell<&Int> {
            let local = 73; slot.entry = Cell.Occupied(&local);
            exchange(&mut slot.entry, Cell.Vacant)
        }", "local"),
        ("type Slot is { entry: Cell<&Int>, adjacent: Int };",
         "fn escape() -> Cell<&Int> {
             let mut slot = Slot { entry: Cell.Vacant, adjacent: 73 };
             slot.entry = Cell.Occupied(&slot.adjacent);
             exchange(&mut slot.entry, Cell.Vacant)
         }", "slot"),
    ] {
        let result = imported_diagnostics([("consumer", format!("{EXCHANGING_CELL} {declarations} {source}").into())]);
        assert!(result.iter().any(|e| e.contains(shorter) && e.contains("does not live long enough")), "{result:?}");
    }
}

#[test]
fn moving_a_slots_contents_back_does_not_keep_its_address_borrowed() {
    for (params, ty) in [("<T>", "T"), ("", "&Int"), ("", "Int")] {
        for operation in ["slot.take()", "exchange(slot,Cell.Vacant)"] {
            let program = format!("{EXCHANGING_CELL} fn restore{params}(slot:&mut Cell<{ty}>) {{
                let original={operation}; *slot=original;
            }}");
            let errors = imported_diagnostics([("consumer", program.into())]);
            assert!(errors.is_empty(), "{params} {ty} {operation}: {errors:?}");
        }
    }
}

#[test]
fn moving_an_input_payload_preserves_its_source_and_exclusive_ownership() {
    let transfer = "fn transfer(src:&mut Cell<&Int>,dst:&mut Cell<&Int>) { *dst=src.take(); }";
    let good = imported_diagnostics([("consumer",format!("{EXCHANGING_CELL} {transfer}").into())]);
    assert!(good.is_empty(), "{good:?}");
    for (program, reason) in [
        ("fn read()->Cell<&Int> { let small=17; let mut src=Cell.Occupied(&small); src.take() }",
            "does not live long enough"),
        ("fn set(dst:&mut Cell<&Int>) { let small=17; let _=exchange(dst,Cell.Occupied(&small)); }",
            "does not live long enough"),
        ("fn set(dst:&mut Cell<&Int>) { let small=17; let mut src=Cell.Occupied(&small); transfer(&mut src,dst); }",
            "does not live long enough"),
        ("fn set(src:&mut Cell<&mut Int>, dst:&mut Cell<&mut Int>) { let old=src.take(); *src=old; *dst=old; }",
            "used after move"),
        ("type Label is { number:Int }; implement Label { fn take(&mut self)->Cell<&Int> { Cell.Occupied(&self.number) } }
          fn read(mut label:Label)->Cell<&Int> { label.take() }", "does not live long enough"),
    ] {
        let errors = imported_diagnostics([("consumer", format!("{EXCHANGING_CELL} {transfer} {program}").into())]);
        assert!(errors.iter().any(|error| error.contains(reason)), "{program}: {errors:?}");
    }
}

#[test]
fn an_exchanging_signature_cannot_return_a_local_storage_address() {
    let errors = diagnostics(
        "type Holder<T> is { public value:T, public marker:Int };
         fn exchange<T>(slot:&mut Holder<T>, replacement:T)->&Int { &slot.marker }",
        "fn escape(mut stored:Holder<Int>)->&Int { exchange(&mut stored,7) }",
    );
    assert!(errors.iter().any(|error| error.contains("stored")
        && error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_forwarder_cannot_substitute_an_unrelated_value_for_the_old_slot() {
    let errors = diagnostics(
        "fn exchange<T>(slot:&mut T, replacement:T)->T { replacement }
         fn forward<T>(slot:&mut T, replacement:T)->T { exchange(slot,replacement) }",
        "fn escape(slot:&mut &Int)->&Int { let local=7; forward(slot,&local) }",
    );
    assert!(errors.iter().any(|error| error.contains("local") &&
        error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn exchanging_a_value_cannot_install_a_local_loan_in_caller_storage() {
    let errors = diagnostics(
        "fn exchange<T>(slot:&mut T, new_value:T)->T { @intrinsic(\"replace\",slot,new_value) }",
        "fn install(slot:&mut &Int) { let local=5; let old=exchange(slot,&local); }",
    );
    assert!(errors.iter().any(|error| error.contains("local") &&
        (error.contains("does not live long enough") || error.contains("shorter"))), "{errors:?}");
}

#[test]
fn exchanging_with_a_type_supplied_default_preserves_an_owned_payload() {
    let errors = diagnostics(
        r#"type Fresh is protocol { fn fresh()->Self; };
        type Holder<T> is { public value:T };
        fn exchange<T>(slot:&mut T, replacement:T)->T { @intrinsic("replace",slot,replacement) }
        fn take<T:Fresh>(slot:&mut T)->T { exchange(slot,T.fresh()) }"#,
        "fn select<T:Fresh>(mut owned:Holder<T>)->T { take(&mut owned.value) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn exchanging_one_field_keeps_its_previous_borrow_separate_from_its_sibling() {
    let source = r#"type Pair is { public left:&Int, public right:&Int };
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }"#;
    let good = diagnostics(source, "fn chosen(from:&Int, incoming:&Int)->&Int {
        let short=9; let mut pair=Pair{left:from,right:&short}; exchange(&mut pair.left,incoming)
    }");
    assert!(good.is_empty(), "{good:?}");
    for write in ["pair.right=&short;", "{ let alias=&mut pair; alias.right=&short; }"] {
        let good = diagnostics(source, &format!("fn chosen(from:&Int, incoming:&Int)->&Int {{
            let short=9; let mut pair=Pair{{left:from,right:from}}; {write}
            exchange(&mut pair.left,incoming)
        }}"));
        assert!(good.is_empty(), "{write}: {good:?}");
    }
    let bad = diagnostics(source, "fn chosen(from:&Int, incoming:&Int)->&Int {
        let short=9; let mut pair=Pair{left:&short,right:from}; exchange(&mut pair.left,incoming)
    }");
    assert!(bad.iter().any(|error| error.contains("short") && error.contains("does not live long enough")), "{bad:?}");
}

#[test]
fn writing_a_short_loan_through_an_alias_discards_old_field_provenance() {
    let declarations = r#"type Pair is { public left:&Int, public right:&Int };
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }"#;
    for caller in [
        "fn chosen(from:&Int,incoming:&Int)->&Int {
            let short=5; let mut pair=Pair{left:from,right:from};
            { let alias=&mut pair; alias.left=&short; }
            exchange(&mut pair.left,incoming)
        }",
        "fn chosen(from:&Int,incoming:&Int)->&Int {
            let mut pair=Pair{left:from,right:from};
            { let short=5; let alias=&mut pair; alias.left=&short; }
            exchange(&mut pair.left,incoming)
        }",
        "fn chosen(from:&Int,incoming:&Int)->&Int {
            let short=5; let mut pair=Pair{left:from,right:from};
            { let alias=&mut pair; let inner=&mut *alias; inner.left=&short; }
            exchange(&mut pair.left,incoming)
        }",
        "fn chosen(from:&Int,incoming:&Int)->&Int {
            let short=5; let mut pair=Pair{left:from,right:from};
            { let alias=&mut pair; { let pair=Pair{left:from,right:from}; alias.left=&short; } }
            exchange(&mut pair.left,incoming)
        }",
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(errors.iter().any(|error| error.contains("short") && error.contains("does not live long enough")), "{caller}: {errors:?}");
    }
    let errors = diagnostics(declarations, "type Through is {public target:&mut Pair};
        implement Through { fn store(&mut self) { let short=5; self.target.left=&short; } }");
    assert!(errors.iter().any(|error| error.contains("short") && error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn writing_a_managed_loan_through_a_raw_pointer_cannot_reuse_old_field_provenance() {
    let scalar = diagnostics("", "fn write(raw:*mut Int, value:Int) {
        unsafe { *raw=value; };
    }");
    assert!(scalar.is_empty(), "{scalar:?}");
    let errors = diagnostics(
        r#"type Pair is { public left:&Int, public right:&Int };
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }"#,
        "fn chosen(from:&Int,incoming:&Int)->&Int {
            let short=5; let mut pair=Pair{left:from,right:from};
            unsafe { let raw=(&mut pair) as *mut Pair; (*raw).left=&short; }
            exchange(&mut pair.left,incoming)
        }",
    );
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the original carrier")), "{errors:?}");
}

#[test]
fn a_borrowed_receiver_can_return_its_own_type_with_different_provenance() {
    let declaration = "type Duplicate is protocol {fn duplicate(&self)->Self;};";
    let caller = "fn receive(input:&Int)->Payload {
        let local=Payload{ptr:input,marker:2}; local.duplicate()
    }";
    for (pointer, borrows_local) in [("self.ptr", false), ("&self.marker", true)] {
        let implementation = format!("{declaration}
            implement Duplicate for Payload {{
                fn duplicate(&self)->Self {{Payload{{ptr:{pointer},marker:self.marker}}}}
            }}");
        let errors = diagnostics(&implementation, caller);
        if borrows_local {
            assert!(errors.iter().any(|error| error.contains("local")
                && error.contains("does not live long enough")), "{errors:?}");
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn generic_forwarders_preserve_the_selected_shared_receivers_result_origins() {
    let contract = "public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public type Other is protocol { fn duplicate(&self)->Self; };
        public fn duplicate_value<T:Duplicate>(value:&T)->T { value.duplicate() }
        public fn relay<T:Duplicate>(value:&T)->T { duplicate_value(value) }";
    for (field, input, short) in [
        ("self.ptr", "incoming", None),
        ("self.ptr", "&short", Some("short")),
        ("&self.marker", "incoming", Some("local")),
    ] {
        for operation in [
            "duplicate_value(&local)",
            "relay(&local)",
            "let via=relay; via(&local)",
            "let via:fn(&Payload)->Payload=relay; via(&local)",
        ] {
            let other = if field == "self.ptr" { "&self.marker" } else { "self.ptr" };
            let client = format!("mount api.{{Duplicate,Other,duplicate_value,relay}};
                type Payload is {{ptr:&Int,marker:Int}};
                implement Other for Payload {{
                    fn duplicate(&self)->Self {{Payload{{ptr:{other},marker:self.marker}}}}
                }}
                implement Duplicate for Payload {{
                    fn duplicate(&self)->Self {{Payload{{ptr:{field},marker:self.marker}}}}
                }}
                fn receive(incoming:&Int)->Payload {{
                    let short=5; let local=Payload{{ptr:{input},marker:2}}; {operation}
                }}");
            let errors = imported_diagnostics([("api",contract.into()),("consumer",client.into())]);
            match short {
                None => assert!(errors.is_empty(), "{operation} {field}: {errors:?}"),
                Some(binding) => assert!(errors.iter().any(|error| error.contains(binding)
                    && error.contains("does not live long enough")), "{operation} {field}: {errors:?}"),
            }
        }
    }
}

#[test]
fn a_reassigned_or_runtime_selected_callable_cannot_supply_a_fixed_return_origin() {
    let functions = "fn detached(p:&Payload)->Payload { Payload{ptr:p.ptr,marker:p.marker} }
        fn lending(p:&Payload)->Payload { Payload{ptr:&p.marker,marker:p.marker} }";
    for (extra, application) in [
        ("", "let mut via:fn(&Payload)->Payload=detached; via=lending; via(&local)"),
        (", via:fn(&Payload)->Payload", "via(&local)"),
    ] {
        let client = format!("fn run(incoming:&Int{extra})->Payload {{
            let local=Payload{{ptr:incoming,marker:1}}; {application}
        }}");
        let errors = diagnostics(functions, &client);
        assert!(errors.iter().any(|error| error.contains("local")
            && error.contains("does not live long enough")), "{application}: {errors:?}");
    }
}

#[test]
fn retaining_a_named_body_keeps_the_ascribed_callable_monomorphic() {
    let errors = diagnostics("fn echo<T>(input:T)->T {input}",
        "fn wrong()->Bool {let only_int:fn(Int)->Int=echo; only_int(true)}");
    assert!(!errors.is_empty(), "a stored fn(Int)->Int accepted a Bool argument");
    let accepted = diagnostics("fn echo<T>(input:T)->T {input}",
        "fn right()->Int {let only_int:fn(Int)->Int=echo; only_int(4)}");
    assert!(accepted.is_empty(), "{accepted:?}");
}

#[test]
fn a_returned_closure_checks_the_concrete_member_on_its_owned_capture() {
    let api = "public type Duplicate is protocol { fn duplicate(&self)->Self; };
        public type Other is protocol { fn duplicate(&self)->Self; };
        public type Work<T> is { public run:async fn()->T };
        public fn prepare<T:Duplicate>(item:T)->Work<T> {
            Work {run:move || -> T {item.duplicate()}}
        }
        public fn through<T:Duplicate>(item:T)->Work<T> {prepare(item)}";
    for (field, lends) in [("self.ptr", false), ("&self.marker", true)] {
        let other = if lends { "self.ptr" } else { "&self.marker" };
        for expression in ["prepare(item)", "through(item)", "let f = through; f(item)"] {
            let client = format!("mount api.{{Duplicate,Other,Work,prepare,through}};
                type Payload is {{ptr:&Int, marker:Int}};
                implement Other for Payload {{
                    fn duplicate(&self)->Self {{Payload{{ptr:{other},marker:self.marker}}}}
                }}
                implement Duplicate for Payload {{
                    fn duplicate(&self)->Self {{Payload{{ptr:{field},marker:self.marker}}}}
                }}
                fn build(incoming:&Int)->Work<Payload> {{
                    let item=Payload{{ptr:incoming,marker:9}}; {expression}
                }}");
            let errors = imported_diagnostics([("api", api.into()), ("consumer", client.into())]);
            if lends {
                assert!(errors.iter().any(|e| e.contains("captured receiver") && e.contains("item")),
                    "{expression}: {errors:?}");
            } else {
                assert!(errors.is_empty(), "{expression}: {errors:?}");
            }
        }
    }
}

#[test]
fn typed_raw_stores_retain_the_value_in_the_addressed_record_field() {
    for operation in ["ptr_write", "ptr_write_volatile", "intrinsic_ptr_write"] {
        let declarations = format!(r#"type Pair is {{ public left:&Int, public right:&Int }};
            fn exchange<T>(slot:&mut T, value:T)->T {{ @intrinsic("replace",slot,value) }}
            unsafe fn store<T>(value:T, destination:*mut T) {{ @intrinsic("{operation}",destination,value) }}"#);
        for field in ["left", "right"] {
            for store in [
                format!(r#"@intrinsic("{operation}",(&mut pair.{field}) as *mut &Int,&short)"#),
                format!("store(&short,(&mut pair.{field}) as *mut &Int)"),
                format!("let raw=(&mut pair.{field}) as *mut &Int; let alias=raw; store(&short,alias)"),
            ] {
                let source = format!("fn caller(from:&Int,incoming:&Int)->&Int {{
                    let short=5; let mut pair=Pair{{left:from,right:from}};
                    unsafe {{ {store}; }}; exchange(&mut pair.left,incoming)
                }}");
                let errors = diagnostics(&declarations, &source);
                if field == "left" {
                    assert!(errors.iter().any(|error| error.contains("short") && error.contains("does not live long enough")),
                        "{store}: {errors:?}");
                } else {
                    assert!(errors.is_empty(), "{store}: {errors:?}");
                }
            }
        }
    }
}

#[test]
fn an_exchange_through_an_exclusive_reborrow_keeps_old_and_new_loans_separate() {
    let exchange = r#"fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }"#;
    for (previous, replacement, result, escapes) in [
        ("input", "input", "old", false),
        ("&short", "input", "old", true),
        ("input", "&short", "old", false),
        ("input", "&short", "slot", true),
    ] {
        let caller = format!(r#"fn read(input:&Int)->Payload {{
            let short=7;
            let mut slot=Payload{{ptr:{previous},marker:1}};
            let destination=&mut slot;
            let old=exchange(&mut *destination,Payload{{ptr:{replacement},marker:2}});
            {result}
        }}"#);
        let errors = diagnostics(exchange, &caller);
        if escapes {
            assert!(errors.iter().any(|error| error.contains("short") && error.contains("does not live long enough")),
                "{caller}: {errors:?}");
        } else {
            assert!(errors.is_empty(), "{caller}: {errors:?}");
        }
    }
}

#[test]
fn an_exchange_through_a_user_dereference_cannot_erase_the_inner_loan() {
    let declarations = r#"
        type Deref is protocol { type Target; fn deref(&self)->&Self.Target; };
        type DerefMut is protocol { type Target; fn deref_mut(&mut self)->&mut Self.Target; };
        type Holder is { item:Payload };
        implement Deref for Holder { type Target=Payload; fn deref(&self)->&Payload { &self.item } }
        implement DerefMut for Holder { type Target=Payload; fn deref_mut(&mut self)->&mut Payload { &mut self.item } }
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }
    "#;
    assert!(diagnostics(declarations, "").is_empty());
    let errors = diagnostics(declarations, r#"fn escape(input:&Int)->Payload {
        let short=7; let mut holder=Holder{item:Payload{ptr:&short,marker:1}};
        exchange(&mut *holder,Payload{ptr:input,marker:2})
    }"#);
    assert!(errors.iter().any(|error| error.contains("does not live long enough")), "{errors:?}");
}

#[test]
fn a_raw_pointer_argument_cannot_hide_writes_by_an_opaque_callee() {
    let declarations = r#"type Pair is { public left:&Int, public right:&Int };
        fn exchange<T>(slot:&mut T, value:T)->T { @intrinsic("replace",slot,value) }
        fn selected(slot:*mut &Int, value:&Int) {}"#;
    let errors = diagnostics(declarations, "fn caller(selected:fn(*mut &Int,&Int),from:&Int,incoming:&Int)->&Int {
        let short=5; let mut pair=Pair{left:from,right:from};
        unsafe { selected((&mut pair.left) as *mut &Int,&short); };
        exchange(&mut pair.left,incoming)
    }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the lifetime")), "{errors:?}");
    let bad = diagnostics("", r#"fn caller(raw:*mut &Int) { let short=5;
        unsafe { @intrinsic("ptr_write",raw,&short); }; }"#);
    assert!(bad.iter().any(|error| error.contains("cannot establish the original carrier")
        || error.contains("does not live long enough")), "{bad:?}");
    let bad = diagnostics("", r#"fn caller(raw:*const Int) { unsafe { @intrinsic("ptr_write",raw,2); }; }"#);
    assert!(bad.iter().any(|error| error.contains("requires a writable pointer")), "{bad:?}");
}

#[test]
fn an_imported_raw_store_exposes_its_unit_result_and_addressed_slot() {
    let provider = r#"public unsafe fn put<T>(value:T, address:*mut T) {
        @intrinsic("ptr_write",address,value)
    }"#;
    for field in ["left", "right"] {
        let consumer = format!(r#"mount owner.{{put as write}};
            type Pair is {{public left:&Int,public right:&Int}};
            fn exchange<T>(slot:&mut T,value:T)->T {{ @intrinsic("replace",slot,value) }}
            fn read(from:&Int,incoming:&Int)->&Int {{
                let short=5; let mut pair=Pair{{left:from,right:from}};
                unsafe {{write(&short,(&mut pair.{field}) as *mut &Int);}};
                exchange(&mut pair.left,incoming)
            }}"#);
        let errors = imported_diagnostics([("owner", provider.into()), ("consumer", consumer.into())]);
        if field == "left" {
            assert!(errors.iter().any(|error| error.contains("short")
                && error.contains("does not live long enough")), "{errors:?}");
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
    let wrong = imported_diagnostics([
        ("owner", provider.into()),
        ("consumer", "mount owner.put; fn wrong(address:*mut Int)->Int {unsafe {put(2,address)}}".into()),
    ]);
    assert!(wrong.iter().any(|error| error.contains("Unit") && error.contains("Int")), "{wrong:?}");
}

#[test]
fn writing_a_reference_slot_discards_its_previous_exact_identity() {
    for (operation, escapes) in [
        (r#"@intrinsic("ptr_write",address,&short)"#, true),
        (r#"@intrinsic("ptr_write",address,from)"#, false),
        ("*address=&short", true),
        ("*address=from", false),
        ("callback(address,&short)", true),
    ] {
        let caller = format!("fn caller(from:&Int, callback:fn(*mut &Int,&Int))->&Int {{
            let short=5; let mut slot=from;
            unsafe {{ let address=(&mut slot) as *mut &Int; {operation}; }};
            let result=slot; result
        }}");
        let errors = diagnostics("", &caller);
        if escapes {
            assert!(errors.iter().any(|error| error.contains("does not live long enough")
                || error.contains("cannot establish the lifetime")), "{operation}: {errors:?}");
        } else {
            assert!(errors.is_empty(), "{operation}: {errors:?}");
        }
    }
}

#[test]
fn retiring_a_raw_pointer_in_a_closed_callee_preserves_the_pointee() {
    for permission in ["*mut", "*volatile mut"] {
        let declarations = format!(r#"
            type Pair is {{ public left:&Int, public right:&Int }};
            fn exchange<T>(slot:&mut T, value:T)->T {{ @intrinsic("replace",slot,value) }}
            fn ptr_write(slot:{permission} &Int, value:&Int) {{}}
            fn forward(slot:{permission} &Int, value:&Int) {{ ptr_write(slot,value); }}
        "#);
        for selected in ["ptr_write", "forward"] {
            let caller = format!("fn caller(from:&Int,incoming:&Int)->&Int {{
                let short=5; let mut pair=Pair{{left:from,right:from}};
                unsafe {{ {selected}((&mut pair.left) as {permission} &Int,&short); }};
                exchange(&mut pair.left,incoming)
            }}");
            let errors = diagnostics(&declarations, &caller);
            assert!(errors.is_empty(), "{permission} {selected}: {errors:?}");
        }
    }
}

#[test]
fn retiring_a_raw_pointer_does_not_discharge_a_sibling_parameters_destructor() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine DeferredWrite is {target:&mut Payload,source:&Int};
        implement Drop for DeferredWrite {fn drop(&mut self) {self.target.ptr=self.source;}}
        fn finish(address:*mut Int, pending:DeferredWrite) {}";
    assert!(diagnostics(declarations, "").is_empty());
    let errors = diagnostics(declarations, "fn caller(input:&Int)->Payload {
        let mut cell=0; let mut container=Payload{ptr:input,marker:2};
        {let local=3; finish((&mut cell) as *mut Int,DeferredWrite{target:&mut container,source:&local});}
        Payload{ptr:container.ptr,marker:container.marker}
    }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the lifetime")), "{errors:?}");
}

#[test]
fn branch_results_keep_only_the_loans_in_the_returned_payload() {
    for (source, escapes) in [("input", false), ("&local", true)] {
        let caller = format!("fn receive(input:&Int,choose:Bool)->Payload {{
            let local=3;
            if choose {{
                let temporary=Payload{{ptr:&local,marker:1}};
                Payload{{ptr:{source},marker:temporary.marker}}
            }} else {{Payload{{ptr:input,marker:2}}}}
        }}");
        let errors = diagnostics("", &caller);
        if escapes {
            assert!(errors.iter().any(|error| error.contains("local")
                && error.contains("does not live long enough")), "{errors:?}");
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn a_returned_reference_to_the_lookup_key_keeps_its_real_loan() {
    let errors = diagnostics(
        "fn selected(source:&Payload, key:&Int)->Payload { Payload {ptr:key,marker:source.marker} }",
        "fn receive(container:&Payload)->Payload { let key=3; selected(container,&key) }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("key") && e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn a_returned_reference_to_container_storage_keeps_its_real_loan() {
    let errors = diagnostics(
        "fn selected(source:&Payload, key:&Int)->Payload { Payload {ptr:&source.marker,marker:*key} }",
        "fn receive(input:&Int)->Payload { let container=Payload{ptr:input,marker:2}; selected(&container,input) }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("container") && e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn a_payload_written_through_a_call_keeps_the_injected_loan() {
    let errors = diagnostics(
        "fn replace(target:&mut Payload, value:&Int) { target.ptr=value; } fn selected(source:&Payload)->Payload { Payload {ptr:source.ptr,marker:source.marker} }",
        "fn receive(input:&Int)->Payload { let mut container=Payload{ptr:input,marker:2}; { let local=3; replace(&mut container,&local); } selected(&container) }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn an_unknown_mutating_call_cannot_create_an_untracked_self_reference() {
    let errors = diagnostics(
        "fn replace(target:&mut Payload) { target.ptr=&target.marker; }",
        "fn receive(input:&Int)->Payload { let mut container=Payload{ptr:input,marker:2}; replace(&mut container); Payload{ptr:container.ptr,marker:container.marker} }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")
                || e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn source_owned_readonly_calls_do_not_invalidate_stored_payloads() {
    let errors = diagnostics(
        "fn selected(source:&mut Payload, key:&Int)->Payload { Payload {ptr:source.ptr,marker:source.marker} }",
        "fn receive(input:&Int)->Payload { let mut container=Payload{ptr:input,marker:2}; let key=3; selected(&mut container,&key) }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn dereferencing_an_invalidated_payload_cannot_hide_its_unknown_loans() {
    let errors = diagnostics(
        "fn replace(target:&mut Payload) { target.ptr=&target.marker; }",
        "fn receive(input:&Int)->Payload { let mut container=Payload{ptr:input,marker:2}; replace(&mut container); *(&container) }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")
                || e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn method_writes_cannot_install_a_shorter_lived_reference() {
    let errors = diagnostics(
        "implement Payload { fn replace(&mut self,value:&Int) { self.ptr=value; } }",
        "fn receive(input:&Int)->Payload { let mut container=Payload{ptr:input,marker:2}; { let local=3; container.replace(&local); } Payload{ptr:container.ptr,marker:container.marker} }",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn scalar_only_destinations_do_not_acquire_a_stored_reference_contract() {
    let errors = diagnostics(
        "fn replace(target:&mut Int,value:&Int) {*target=*value;}",
        "fn receive(input:&Int)->Int {let mut target=0; {let local=3; replace(&mut target,&local);} target}",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn reassigned_function_values_do_not_reuse_another_bodys_return_rule() {
    let declarations = "fn readonly(target:&mut Payload,source:&Int) {} fn replace(target:&mut Payload,source:&Int) {target.ptr=source;}";
    assert!(
        diagnostics(declarations, "").is_empty(),
        "the declared bodies must be valid"
    );
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2}; let mut operation=readonly; operation=replace; {let local=3; operation(&mut container,&local);} Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("does not live long enough")
                || e.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn a_complete_assignment_restores_the_new_values_payload_provenance() {
    let errors = diagnostics(
        "fn touch(target:&mut Payload) {target.marker=4;} fn selected(source:&Payload)->Payload {Payload{ptr:source.ptr,marker:source.marker}}",
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2}; touch(&mut container); container=Payload{ptr:input,marker:9}; selected(&container)}",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn conditional_replacement_does_not_erase_the_unwritten_branch() {
    let errors = diagnostics(
        "fn touch(target:&mut Payload) {target.ptr=&target.marker;}",
        "fn receive(input:&Int,change:Bool)->Payload {let mut container=Payload{ptr:input,marker:2}; touch(&mut container); if change {container=Payload{ptr:input,marker:9};} Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors
            .iter()
            .any(|e| e.contains("cannot establish the lifetime")
                || e.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn renamed_imports_keep_the_selected_owners_return_rule() {
    for (payload, accepted) in [("source.ptr", true), ("key", false)] {
        for call in ["choose", "service.selected"] {
            let errors = imported_diagnostics([
                ("owner", format!("public type Payload is {{public ptr:&Int,public marker:Int}}; public fn selected(source:&Payload,key:&Int)->Payload {{Payload{{ptr:{payload},marker:source.marker}}}}").into()),
                ("decoy", "public type Payload is {public ptr:&Int,public marker:Int}; public fn selected(source:&Payload,key:&Int)->Payload {Payload{ptr:key,marker:source.marker}}".into()),
                ("consumer", format!("mount decoy.*; mount owner.{{self as service,Payload as Carrier,selected as choose}}; fn receive(input:&Int)->Carrier {{let container=Carrier{{ptr:input,marker:2}}; let key=3; {call}(&container,&key)}}").into()),
            ]);
            if accepted {
                assert!(errors.is_empty(), "{errors:?}");
            } else {
                assert!(
                    errors.iter().any(|error| error.contains("key")
                        && error.contains("does not live long enough")),
                    "{errors:?}"
                );
            }
        }
    }
}

#[test]
fn implicit_local_cleanup_cannot_hide_a_payload_write() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine DeferredWrite is {target:&mut Payload,source:&Int};
        implement Drop for DeferredWrite {fn drop(&mut self) {self.target.ptr=self.source;}}
        fn replace_later(target:&mut Payload,source:&Int) {
            let pending=DeferredWrite{target,source}; ()
        }";
    assert!(
        diagnostics(declarations, "").is_empty(),
        "the destructor and callable must be valid"
    );
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         {let local=3;replace_later(&mut container,&local);}
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("does not live long enough")
                || error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn owned_arguments_carry_mutable_storage_into_implicit_cleanup() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine DeferredWrite is {target:&mut Payload,source:&Int};
        implement Drop for DeferredWrite {fn drop(&mut self) {self.target.ptr=self.source;}}
        fn finish(pending:DeferredWrite) {}";
    assert!(
        diagnostics(declarations, "").is_empty(),
        "the destructor and callable must be valid"
    );
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         {let local=3;finish(DeferredWrite{target:&mut container,source:&local});}
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("does not live long enough")
                || error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn whole_parameter_transfer_preserves_payload_provenance() {
    let declarations = "fn forward<T>(value:T)->T {value}";
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {
            let container=Payload{ptr:input,marker:2}; forward(container)
        }",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn whole_parameter_transfer_does_not_erase_a_local_payload_loan() {
    for (declarations, call) in [
        ("fn forward<T>(value:T)->T {value}", "forward(container)"),
        (
            "implement Payload {fn forward(&self,value:Payload)->Payload {value}}",
            "container.forward(container)",
        ),
    ] {
        assert!(diagnostics(declarations, "").is_empty());
        let errors = diagnostics(
            declarations,
            &format!("fn receive()->Payload {{
                let local=3; let container=Payload{{ptr:&local,marker:2}};
                {call}
            }}"),
        );
        assert!(
            errors.iter().any(|error|
                error.contains("local") && error.contains("does not live long enough")),
            "{call}: {errors:?}"
        );
    }
}

#[test]
fn a_consuming_identity_method_transfers_only_its_receivers_loans() {
    for receiver in ["self", "mut self"] {
        let method = format!("implement Payload {{fn through({receiver}, ignored:&Int)->Payload {{self}}}}");
        let valid = diagnostics(&method, "fn keep(input:&Int)->Payload {
            let local=7; let ticket=Payload{ptr:input,marker:2}; ticket.through(&local)
        }");
        assert!(valid.is_empty(), "{receiver}: {valid:?}");
        let invalid = diagnostics(&method, "fn leak(input:&Int)->Payload {
            let local=7; let ticket=Payload{ptr:&local,marker:2}; ticket.through(input)
        }");
        assert!(invalid.iter().any(|error|
            error.contains("local") && error.contains("does not live long enough")), "{receiver}: {invalid:?}");
    }
}

#[test]
fn returning_self_still_checks_cleanup_of_each_other_argument() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine Pending is {target:&mut Payload,source:&Int};
        implement Drop for Pending {fn drop(&mut self) {self.target.ptr=self.source;}}
        implement Payload {fn through(self,pending:Pending)->Payload {self}}";
    assert!(diagnostics(declarations, "").is_empty());
    let errors = diagnostics(declarations, "fn leak(input:&Int)->Payload {
        let mut result=Payload{ptr:input,marker:3}; let ticket=Payload{ptr:input,marker:5};
        {let local=7; ticket.through(Pending{target:&mut result,source:&local});}
        Payload{ptr:result.ptr,marker:result.marker}
    }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the lifetime")), "{errors:?}");
}

#[test]
fn transferred_parameter_does_not_erase_another_parameters_cleanup() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine DeferredWrite is {target:&mut Payload,source:&Int};
        implement Drop for DeferredWrite {fn drop(&mut self) {self.target.ptr=self.source;}}
        fn forward_with_cleanup<T>(value:T,pending:DeferredWrite)->T {value}";
    assert!(diagnostics(declarations, "").is_empty());
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         {let local=3; forward_with_cleanup(7,DeferredWrite{target:&mut container,source:&local});}
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors.iter().any(|error| error.contains("does not live long enough")
            || error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn transferred_parameter_does_not_erase_local_cleanup() {
    let declarations = "type Drop is protocol {fn drop(&mut self);};
        type affine DeferredWrite is {target:&mut Payload,source:&Int};
        implement Drop for DeferredWrite {fn drop(&mut self) {self.target.ptr=self.source;}}
        fn forward_with_cleanup<T>(value:T,target:&mut Payload,source:&Int)->T {
            let pending=DeferredWrite{target,source}; value
        }";
    assert!(diagnostics(declarations, "").is_empty());
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         {let local=3; forward_with_cleanup(7,&mut container,&local);}
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors.iter().any(|error| error.contains("does not live long enough")
            || error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn reference_and_scalar_locals_have_closed_cleanup() {
    let errors = diagnostics(
        "fn selected(source:&mut Payload,key:&Int)->Payload {
            let alias=source; let marker=alias.marker;
            Payload{ptr:alias.ptr,marker}
        }",
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         let key=3;selected(&mut container,&key)}",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_user_deref_body_is_not_a_direct_field_derivation() {
    let declarations = "type Deref is protocol {type Target;fn deref(&self)->&Self.Target;};
        type Wrapper is {value:Payload};
        implement Deref for Wrapper {
            type Target=Payload;
            fn deref(&self)->&Payload {&self.value}
        }
        fn selected(source:&Wrapper,key:&Int)->Payload {
            Payload{ptr:source.ptr,marker:source.marker}
        }";
    assert!(
        diagnostics(declarations, "").is_empty(),
        "the selected Deref body must be valid"
    );
    let errors = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let local=3;
         let wrapper=Wrapper{value:Payload{ptr:&local,marker:2}};
         selected(&wrapper,input)}",
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("does not live long enough")),
        "{errors:?}"
    );
}

#[test]
fn an_unknown_callable_environment_invalidates_reachable_payload_facts() {
    let errors = diagnostics(
        "fn execute(operation:fn()) {operation();}",
        "fn receive(input:&Int)->Payload {let mut container=Payload{ptr:input,marker:2};
         {let local=3;execute(|| {container.ptr=&local;});}
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("does not live long enough")
                || error.contains("cannot establish the lifetime")),
        "{errors:?}"
    );
}

#[test]
fn a_closed_callback_does_not_erase_unrelated_payload_facts() {
    let errors = diagnostics(
        "fn execute(operation:fn(Int)->Int) {operation(3);}",
        "fn receive(input:&Int)->Payload {let container=Payload{ptr:input,marker:2};
         execute(|value| value);
         Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn empty_record_layouts_preserve_nominal_identity() {
    let declarations = "type First is {}; type Second is {};
        fn consume(first:First) {}";
    let valid = diagnostics(
        declarations,
        "fn receive(input:&Int)->Payload {let container=Payload{ptr:input,marker:2};
         consume(First{}); Payload{ptr:container.ptr,marker:container.marker}}",
    );
    assert!(valid.is_empty(), "{valid:?}");
    let invalid = diagnostics(declarations, "fn wrong(second:Second) {consume(second);}");
    assert!(
        invalid.iter().any(|error| error.contains("mismatch")),
        "{invalid:?}"
    );
}


#[test]
fn projected_mutable_receivers_preserve_unrelated_payload_origins() {
    let declarations = "type Holder is {item:Payload}; type Outer is {holder:Holder};
        type HolderRef is &mut Holder;
        implement Payload {fn update(&mut self) {self.marker=73;}}";
    for caller in [
        "fn receive(target:&mut Payload,separate:&Payload)->&Int {target.update(); separate.ptr}",
        "fn receive(target:&mut Holder,separate:&Payload)->&Int {target.item.update(); separate.ptr}",
        "fn receive(target:HolderRef,separate:&Payload)->&Int {target.item.update(); separate.ptr}",
        "fn receive(target:&checked mut Holder,separate:&Payload)->&Int {target.item.update(); separate.ptr}",
        "fn receive(target:&unsafe mut Holder,separate:&Payload)->&Int {target.item.update(); separate.ptr}",
        "fn receive(target:&mut Outer,separate:&Payload)->&Int {target.holder.item.update(); separate.ptr}",
        "implement Holder {fn receive(&mut self,separate:&Payload)->&Int {self.item.update(); separate.ptr}}",
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(errors.is_empty(), "{caller}: {errors:?}");
    }
}

#[test]
fn projected_mutable_receivers_do_not_erase_real_shared_loans() {
    let declarations = "type Holder is {item:Payload};
        implement Payload {fn update(&mut self) {self.marker=73;}}";
    for caller in [
        "fn receive(target:&Holder)->&Int {target.item.update(); target.item.ptr}",
        "fn receive(target:&mut Holder)->&Int {let held=&target.item; target.item.update(); held.ptr}",
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(errors.iter().any(|error| error.contains("borrow")
            || error.contains("shared reference")), "{caller}: {errors:?}");
    }
}

#[test]
fn projected_mutable_receivers_keep_stored_local_origins() {
    let declarations = "type Holder is {item:Payload};
        implement Payload {fn replace(&mut self,source:&Int) {self.ptr=source;}}";
    for caller in [
        "fn receive(input:&Int)->Holder {let mut target=Holder{item:Payload{ptr:input,marker:2}};
         {let local=3;target.item.replace(&local);} target}",
        "fn receive(target:&mut Holder) { {let local=3;target.item.replace(&local);} let held=target.item.ptr; }",
        "fn receive(input:&Int)->Holder {let mut target=Holder{item:Payload{ptr:input,marker:2}};
         {let local=3;let alias=&mut target;alias.item.replace(&local);} target}",
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(errors.iter().any(|error| error.contains("does not live long enough")
            || error.contains("cannot establish the lifetime")), "{caller}: {errors:?}");
    }
}


#[test]
fn computed_write_receivers_do_not_gain_an_unproved_storage_identity() {
    let declarations = "type Holder is {item:Payload};
        implement Payload {fn replace(&mut self,source:&Int) {self.ptr=source;}}
        fn selected(a:&mut Holder,b:&mut Holder,first:Bool)->&mut Holder {if first {a} else {b}}";
    let errors = diagnostics(declarations,
        "fn receive(input:&Int,first:Bool)->Holder {
         let mut a=Holder{item:Payload{ptr:input,marker:1}};
         let mut b=Holder{item:Payload{ptr:input,marker:2}};
         {let local=3;selected(&mut a,&mut b,first).item.replace(&local);} a}");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the lifetime")), "{errors:?}");
    // A reference-valued intermediate can point outside both holder slots.
    let indirect = "type Holder is {item:&mut Payload};
        implement Payload {fn replace(&mut self,source:&Int) {self.ptr=source;}}
        fn selected(a:&mut Holder,b:&mut Holder,first:Bool)->&mut Holder {if first {a} else {b}}";
    let errors = diagnostics(indirect,
        "fn receive(a:&mut Holder,b:&mut Holder,first:Bool) {
         let local=3; selected(a,b,first).item.replace(&local); }");
    assert!(errors.iter().any(|error| error.contains("does not live long enough")
        || error.contains("cannot establish the lifetime")), "{errors:?}");
}

#[test]
fn a_selected_helper_retains_the_loans_of_either_conditional_result() {
    let caller = "fn receive(input:&Int, flag:Bool)->Payload {
        let local=3; let container=Payload{ptr:input,marker:1};
        selected(&container, &local, flag)
    }";
    for (left, right, escapes) in [
        ("source.ptr", "source.ptr", false),
        ("key", "source.ptr", true),
        ("source.ptr", "key", true),
    ] {
        let helper = format!("fn selected(source:&Payload, key:&Int, flag:Bool)->Payload {{
            if flag {{ Payload{{ptr:{left},marker:1}} }}
            else {{ Payload{{ptr:{right},marker:2}} }}
        }}");
        let errors = diagnostics(&helper, caller);
        if escapes {
            assert!(errors.iter().any(|error| error.contains("local")
                && error.contains("does not live long enough")), "{errors:?}");
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn an_opaque_field_write_preserves_only_disjoint_inline_payloads() {
    let declarations = "type Branch is { left: Payload, right: Payload };
        type Bundle is { nested: Branch, other: Payload };
        fn update(slot: &mut Payload);
        fn replace_all(slot: &mut Bundle);";
    for projection in ["value.nested.right.ptr", "value.other.ptr"] {
        let source = format!("fn read(mut value:Bundle)->&Int {{
            update(&mut value.nested.left); {projection} }}");
        let errors = diagnostics(declarations, &source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
    let errors = diagnostics(declarations, "fn incoming()->Payload;
        fn after_assignment(mut value:Bundle)->&Int {
            value.nested.left=incoming(); value.nested.right.ptr }");
    assert!(errors.is_empty(), "{errors:?}");
    let errors = diagnostics(declarations, "fn through_alias(mut value:Bundle)->&Int {
        { let target=&mut value.nested.left; update(target); }
        value.other.ptr }");
    assert!(errors.is_empty(), "{errors:?}");
    for (result, expression) in [
        ("&Int", "value.nested.left.ptr"),
        ("Branch", "value.nested"),
        ("Bundle", "value"),
    ] {
        let source = format!("fn read(mut value:Bundle)->{result} {{
            update(&mut value.nested.left); {expression} }}");
        let errors = diagnostics(declarations, &source);
        assert!(errors.iter().any(|error| error.contains("cannot establish the lifetime")),
            "{source}: {errors:?}");
    }
    let errors = diagnostics(declarations, "fn read(mut value:Bundle)->&Int {
        replace_all(&mut value); value.other.ptr }");
    assert!(errors.iter().any(|error| error.contains("cannot establish the lifetime")), "{errors:?}");
}

#[test]
fn disjoint_field_access_keeps_its_own_local_loan_and_opaque_capture_writes() {
    let declarations = "type Pair is { changed: Payload, kept: Payload };
        fn update(value:&mut Payload);";
    let errors = diagnostics(declarations, "fn dangling(input:&Int)->&Int {
        let short=19; let mut value=Pair {
            changed:Payload{ptr:input, marker:1}, kept:Payload{ptr:&short, marker:2}
        };
        update(&mut value.changed); value.kept.ptr }");
    assert!(errors.iter().any(|error| error.contains("short") && error.contains("does not live long enough")),
        "{errors:?}");

    for body in [
        "fn replace_pair(slot:&mut Pair);
         implement Pair { fn after_whole_write(&mut self)->&Int {
             replace_pair(self); self.kept.ptr } }",
        "fn callback_write(mut value:Pair, callback:fn(&mut Payload))->&Int {
            callback(&mut value.kept); value.kept.ptr }",
        "fn captured_write(mut value:Pair)->&Int {
            { let change=|| update(&mut value.kept); change(); } value.kept.ptr }",
    ] {
        let errors = diagnostics(declarations, body);
        assert!(errors.iter().any(|error| error.contains("cannot establish the lifetime")
            || error.contains("borrow")), "{body}: {errors:?}");
    }
}

#[test]
fn generic_storage_handoff_is_independent_of_branch_order() {
    let declarations = "type Error<T> is { guard:T };
        implement<T> Error<T> { fn make(guard:T)->Error<T> { Error { guard } } }
        type Response<T> is Yes(T) | No(Error<T>);
        type Envelope<T> is { poisoned:Bool, data:T };";
    for (yes, no) in [
        ("Response.No(Error.make(self.data))", "Response.Yes(self.data)"),
        ("Response.Yes(self.data)", "Response.No(Error.make(self.data))"),
    ] {
        let body = format!("implement<T> Envelope<T> {{ fn take(self)->Response<T> {{
            if self.poisoned {{ {yes} }} else {{ {no} }} }} }}");
        let errors = diagnostics(declarations, &body);
        assert!(errors.is_empty(), "{body}: {errors:?}");
    }
}

#[test]
fn an_uncertain_write_reaches_only_its_possible_successors() {
    let declarations = "type Carrier is { item:&Int };
        fn change(p:&mut Carrier);
        fn writes(p:&mut Carrier)->Bool;";
    let accepted = diagnostics(declarations,
        "fn inspect(mut p:Carrier, flag:Bool, anchor:&Int)->&Int {
            if flag { change(&mut p); return anchor; } p.item }");
    assert!(accepted.is_empty(), "{accepted:?}");
    for body in [
        "fn after(mut p:Carrier, flag:Bool)->&Int {
            if flag { change(&mut p); } p.item }",
        "fn after_else(mut p:Carrier, flag:Bool)->&Int {
            if flag {} else { change(&mut p); } p.item }",
        "fn guard(mut p:Carrier, flag:Bool, anchor:&Int)->&Int {
            if flag && writes(&mut p) { return anchor; } p.item }",
    ] {
        let errors = diagnostics(declarations, body);
        assert!(errors.iter().any(|error| error.contains("cannot establish the lifetime")),
            "{body}: {errors:?}");
    }
}

#[test]
fn a_method_result_holds_its_inline_field_until_the_last_use() {
    let source = "
        type Entry is { value: Int };
        type Table is { entry: Entry, count: Int };
        implement Entry {
            fn get(&mut self) -> &Int { &self.value }
        }";
    let check = |statement: &str| {
        let caller = format!(
            "fn get(table: &mut Table) -> &Int {{
                let held = table.entry.get();
                {statement}
                held
            }}"
        );
        diagnostics(source, &caller)
    };
    assert!(check("table.count = 2;").is_empty());
    for statement in ["table.entry.value = 2;", "table.entry = Entry { value: 2 };"] {
        let errors = check(statement);
        assert!(errors.iter().any(|e| e.contains("cannot borrow")), "{statement}: {errors:?}");
    }
}

#[test]
fn an_exclusive_input_with_one_lending_field_keeps_its_other_storage_independent() {
    let source = "type Step<A> is Ready(A) | End;
        type Cursor is protocol { type Item; fn step(&mut self) -> Step<Self.Item>; };
        type CursorState<S> is { src: S, count: Int };";
    let check = |statement: &str| {
        let caller = format!("fn next<S: Cursor>(state: &mut CursorState<S>, replacement: S) -> Step<S.Item> {{
            match state.src.step() {{
                Step.Ready(item) => {{ {statement} Step.Ready(item) }},
                Step.End => Step.End,
            }}
        }}");
        diagnostics(source, &caller)
    };
    let errors = check("state.count = state.count + 1;");
    assert!(errors.is_empty(), "{errors:?}");
    for statement in ["state.src = replacement;", "let other = state.src.step();"] {
        let errors = check(statement);
        assert!(errors.iter().any(|e| e.contains("cannot borrow")), "{statement}: {errors:?}");
    }
    let errors = diagnostics(source, "
        type Aliased<S> is { src: S, other: &mut Int };
        fn next<S: Cursor>(state: &mut Aliased<S>) -> Step<S.Item> {
            match state.src.step() {
                Step.Ready(item) => { *state.other = 1; Step.Ready(item) },
                Step.End => Step.End,
            }
        }");
    assert!(errors.iter().any(|e| e.contains("cannot borrow")), "{errors:?}");
}

#[test]
fn a_reborrowed_method_result_keeps_its_borrow_and_allows_use_through_the_handle() {
    for (permission, borrow) in [("&Int", "&"), ("&mut Int", "&mut ")] {
        let declarations=format!("type Entry is {{ value: Int }};
            implement Entry {{
                fn get(&mut self) -> {permission} {{ {borrow}self.value }}
            }}");
        for (access, expected_borrow) in [
            ("", false),
            ("owner.value=4;", true),
            ("entry.value=4;", true),
        ] {
            let caller=format!("fn f()->Int {{
                let mut entry=Entry{{value:2}};
                let owner=&mut entry;
                let held=owner.get();
                {access}
                *held
            }}");
            let errors=diagnostics(&declarations,&caller);
            assert_eq!(errors.iter().any(|e|e.contains("cannot borrow")),expected_borrow,
                "{permission} {access}: {errors:?}");
            if !expected_borrow { assert!(errors.is_empty(), "{caller}: {errors:?}"); }
        }
    }
}

#[test]
fn an_exclusive_field_result_rejects_a_competing_reader() {
    let source = "type Entry is { value:Int, other:Int };
        implement Entry {
            fn get_mut(&mut self)->&mut Int { &mut self.value }
            fn get(&self)->&Int { &self.value }
        }";
    let good = diagnostics(source, "fn run(entry:&mut Entry)->Int {
        let held=entry.get_mut(); entry.other=7; *held=9; *held
    }");
    assert!(good.is_empty(), "{good:?}");
    let readers = diagnostics(source, "fn read(entry:&Entry)->Int {
        let first=entry.get(); let second=entry.get(); *first+*second
    }");
    assert!(readers.is_empty(), "{readers:?}");
    for access in ["let other=&entry.value;", "entry.value=7;"] {
        let caller = format!("fn run(entry:&mut Entry)->Int {{
            let held=entry.get_mut(); {access} *held
        }}");
        let errors = diagnostics(source, &caller);
        assert!(errors.iter().any(|e|e.contains("cannot borrow")), "{caller}: {errors:?}");
    }
}

#[test]
fn temporary_slice_and_pattern_borrows_allow_scoped_use_and_reject_escapes() {
    let declarations = r#"
        type TextBuf is { data: [Byte; 1] };
        implement TextBuf {
            fn empty() -> TextBuf { TextBuf { data: [0] } }
            fn as_bytes(&self) -> &[Byte] { &self.data }
        }
        fn consume_bytes(bytes: &[Byte]) -> Int { 1 }

        type AnyChar is { chars: &[Char] };
        implement AnyChar {
            fn matches(&self, c: Char) -> Bool { true }
        }
        fn char_any_of(chars: &[Char]) -> AnyChar { AnyChar { chars: chars } }
    "#;

    // Valid scoped consumption and named-owner borrows must type-check cleanly.
    let valid = diagnostics(
        declarations,
        r#"
            fn valid_cases() -> Bool {
                let _n1 = consume_bytes(TextBuf.empty().as_bytes());
                let owned = TextBuf.empty();
                let borrowed: &[Byte] = owned.as_bytes();
                let _n2 = consume_bytes(borrowed);

                let m1 = char_any_of(&['a', 'e', 'i']).matches('a');
                let vowels: [Char; 3] = ['a', 'e', 'i'];
                let pat = char_any_of(&vowels);
                m1 && pat.matches('e')
            }
        "#,
    );
    assert!(valid.is_empty(), "expected valid scoped/named borrows, got: {valid:?}");

    // Genuine temporary escapes and local-owner escapes must be rejected with E312.
    for (label, caller) in [
        (
            "binding slice borrowed from temporary receiver",
            r#"fn bad() -> Int { let s: &[Byte] = TextBuf.empty().as_bytes(); consume_bytes(s) }"#,
        ),
        (
            "returning slice borrowed from temporary receiver",
            r#"fn bad() -> &[Byte] { TextBuf.empty().as_bytes() }"#,
        ),
        (
            "binding pattern holding borrow of temporary array",
            r#"fn bad() -> Bool { let pat = char_any_of(&['a', 'e', 'i']); pat.matches('a') }"#,
        ),
        (
            "returning pattern holding borrow of local array",
            r#"fn bad() -> AnyChar { let vowels: [Char; 3] = ['a', 'e', 'i']; char_any_of(&vowels) }"#,
        ),
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("does not live long enough")),
            "{label}: expected temporary/local escape rejection, got: {errors:?}"
        );
    }
}

#[test]
fn thin_ref_guard_binds_derived_borrows_to_guard_scope() {
    let declarations = r#"
        type Drop is protocol { fn drop(&mut self); };
        type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };
        type Result<T, E> is Ok(T) | Err(E);
        implement<T, E> Result<T, E> {
            fn unwrap(self) -> T { match self { Result.Ok(v) => v, Result.Err(_) => panic("err") } }
        }
        type affine HazardGuard is { slot: Int };
        implement Drop for HazardGuard { fn drop(&mut self) {} }
        type affine ThinRefGuard<T> is { ptr: &unsafe T, guard: HazardGuard };
        implement<T> Deref for ThinRefGuard<T> {
            type Target = T;
            fn deref(&self) -> &T { unsafe { &*self.ptr } }
        }
        implement<T> ThinRefGuard<T> {
            fn as_ref(&self) -> &T { unsafe { &*self.ptr } }
        }
        implement<T> Drop for ThinRefGuard<T> { fn drop(&mut self) {} }
        type ThinRef<T> is { ptr: &unsafe T };
        implement<T> ThinRef<T> {
            fn try_deref(&self) -> Result<ThinRefGuard<T>, Int> {
                Result.Ok(ThinRefGuard { ptr: self.ptr, guard: HazardGuard { slot: 0 } })
            }
        }
        fn deref_thin<T>(handle: &ThinRef<T>) -> Result<ThinRefGuard<T>, Int> { handle.try_deref() }
    "#;

    let valid = diagnostics(
        declarations,
        r#"
            fn read_scoped(handle: &ThinRef<Int>) -> Int {
                let guard = deref_thin(handle).unwrap();
                let a: Int = *guard;
                let b: Int = *guard.as_ref();
                a + b
            }
        "#,
    );
    assert!(valid.is_empty(), "scoped ThinRefGuard reads should pass: {valid:?}");

    for (label, caller) in [
        (
            "returning &*guard beyond ThinRefGuard scope",
            r#"fn escape_deref(handle: &ThinRef<Int>) -> &Int { let guard = deref_thin(handle).unwrap(); &*guard }"#,
        ),
        (
            "returning guard.as_ref() beyond ThinRefGuard scope",
            r#"fn escape_as_ref(handle: &ThinRef<Int>) -> &Int { let guard = handle.try_deref().unwrap(); guard.as_ref() }"#,
        ),
    ] {
        let errors = diagnostics(declarations, caller);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("does not live long enough")),
            "{label}: expected E312 borrow escape rejection, got: {errors:?}"
        );
    }
}
