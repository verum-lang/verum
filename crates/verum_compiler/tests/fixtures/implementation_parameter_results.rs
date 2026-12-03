use super::*;
use verum_ast::decl::ImplItemKind;
use verum_ast::source_signature::checked_implementation_parameter_results;

const PROVIDER: &str = r#"
    module archive.equalities;
    public type Feed is protocol { type Item; fn read(&mut self) -> Self.Item; };
    public type Factory<T> is protocol { fn choose<I: Feed<Item = T>>(cursor: I, prior: T) -> T; };
    public type ReadFirst<T> is { value: T };
    public type KeepPrior<T> is { value: T };
    implement<T> Factory<T> for ReadFirst<T> {
        public fn choose<I: Feed<Item = T>>(mut cursor: I, prior: T) -> T { cursor.read() }
    }
    implement<T> Factory<T> for KeepPrior<T> {
        public fn choose<I: Feed<Item = T>>(cursor: I, prior: T) -> T { prior }
    }
"#;
const CLIENT: &str = r#"
    module archive.client;
    mount archive.equalities.{Feed, Factory, ReadFirst, KeepPrior};
    type Number is { value: Int };
    implement Feed for Number { type Item = Int; fn read(&mut self) -> Int { self.value } }
    type Stored is { prior: &Int };
    implement Feed for Stored { type Item = &Int; fn read(&mut self) -> &Int { self.prior } }
    type Inline is { value: Int };
    implement Feed for Inline { type Item = &Int; fn read(&mut self) -> &Int { &self.value } }
"#;

#[test]
fn static_protocol_implementations_publish_and_discharge_their_own_input_conditions() {
    let mut ast = parse(PROVIDER);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let errors = errors(&mut checker, PROVIDER);
    assert!(errors.is_empty(), "{errors:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let mut headers = List::new();
    for item in &ast.items {
        let verum_ast::ItemKind::Impl(block) = &item.kind else { continue };
        let Some(ImplItemKind::Function(function)) = block.items.first().map(|item| &item.kind) else { continue };
        headers.push(checked_implementation_parameter_results(function).expect("checked implementation"));
    }
    assert_eq!(headers.len(), 2);
    let expected = verum_ast::ty::ReceiverResultCondition {
        parameter: 0, protocol: "archive.equalities.Feed".into(), method: "read".into(),
    };
    assert_eq!(headers[0], &[expected]);
    assert!(headers[1].is_empty());

    for interface_only in [true, false] {
        let mut codegen = VbcCodegen::with_config(CodegenConfig::new(OWNER));
        let image = if interface_only {
            codegen.collect_declaration_interface(&[&ast])
        } else {
            codegen.compile_module(&ast)
        }.unwrap();
        let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        let metadata = publish(&decoded).unwrap();
        for eager in [false, true] {
            for (valid, source) in [
                (true, "fn run()->Int { ReadFirst<Int>.choose(Number{value:73}, 0) }"),
                (true, "fn run(n:&Int)->&Int { ReadFirst<&Int>.choose(Stored{prior:n}, n) }"),
                (true, "fn run(n:&Int)->&Int { KeepPrior<&Int>.choose(Inline{value:73}, n) }"),
                (true, "fn scalar<C:Factory<Int>,I:Feed<Item=Int>>(input:I)->Int { C.choose(input,0) } fn run()->Int { scalar<ReadFirst<Int>,Number>(Number{value:73}) }"),
                (false, "fn run(n:&Int)->&Int { ReadFirst<&Int>.choose(Inline{value:73}, n) }"),
                (false, "fn run(n:&Int)->&Int { let local=73; ReadFirst<&Int>.choose(Stored{prior:&local}, n) }"),
                (false, "fn open<C:Factory<&Int>,I:Feed<Item=&Int>>(input:I,n:&Int)->&Int { C.choose(input,n) } fn run(n:&Int)->&Int { open<ReadFirst<&Int>,Inline>(Inline{value:73},n) }"),
            ] {
                let failures = consumer_errors(&metadata, &format!("{CLIENT}{source}"), eager);
                if valid {
                    assert!(failures.is_empty(), "{source}, eager={eager}: {failures:?}");
                } else {
                    assert!(failures.iter().any(|error| error.starts_with("E312 ")), "{source}, eager={eager}: {failures:?}");
                }
            }
        }
        let mut previous = bytes;
        previous[6..8].copy_from_slice(&103u16.to_le_bytes());
        let error = verum_vbc::deserialize::deserialize_module_validated(&previous).unwrap_err();
        assert!(error.to_string().contains("2.104"), "{error}");
    }
}

#[test]
fn mutating_implementation_checks_the_cursor_even_when_it_returns_unit() {
    let provider = r#"
        module archive.equalities;
        public type Part<T> is End | One(T);
        public type Source is protocol { type Item; fn step(&mut self) -> Part<Self.Item>; };
        public type Fill<T> is protocol { fn fill<I: Source<Item = T>>(&mut self, input: I); };
        public type Slot is { value: &Int };
        implement Slot {
            public fn new(value:&Int)->Slot { Slot {value} }
            fn put(&mut self, value:&Int) { self.value=value; }
            public fn finish(self)->&Int { self.value }
        }
        implement Fill<&Int> for Slot {
            public fn fill<I: Source<Item = &Int>>(&mut self, mut input:I) {
                while let Part.One(item) = input.step() { self.put(item); }
            }
        }
    "#;
    let client = r#"
        module archive.client;
        mount archive.equalities.{Part, Source, Fill, Slot};
        type Stored is { prior: &Int, seen: Bool };
        implement Source for Stored {
            type Item=&Int;
            fn step(&mut self)->Part<&Int> {
                if self.seen {return Part.End;} self.seen=true; Part.One(self.prior)
            }
        }
        type Inline is { value:Int, seen:Bool };
        implement Source for Inline {
            type Item=&Int;
            fn step(&mut self)->Part<&Int> {
                if self.seen {return Part.End;} self.seen=true; Part.One(&self.value)
            }
        }
    "#;
    let mut ast = parse(provider);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, provider);
    assert!(failures.is_empty(), "{failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let header = ast.items.iter().find_map(|item| {
        let verum_ast::ItemKind::Impl(block) = &item.kind else { return None };
        block.items.iter().find_map(|item| match &item.kind {
            ImplItemKind::Function(function) if function.name.as_str() == "fill" =>
                checked_implementation_parameter_results(function),
            _ => None,
        })
    }).unwrap();
    assert_eq!(header, &[verum_ast::ty::ReceiverResultCondition {
        parameter: 0, protocol: "archive.equalities.Source".into(), method: "step".into(),
    }]);
    let image = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast]).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let metadata = publish(&decoded).unwrap();
    for eager in [false, true] {
        for (valid, input) in [
            (true, "Stored{prior:n,seen:false}"),
            (false, "Inline{value:73,seen:false}"),
        ] {
            let source = format!("{client} fn run(n:&Int)->&Int {{ let mut slot=Slot.new(n); slot.fill({input}); n }}");
            let failures = consumer_errors(&metadata, &source, eager);
            if valid { assert!(failures.is_empty(), "{input}, eager={eager}: {failures:?}"); }
            else { assert!(failures.iter().any(|e| e.starts_with("E312 ")), "{input}, eager={eager}: {failures:?}"); }
        }
    }
}

#[test]
fn mutating_calls_distinguish_implementation_bounds_from_method_input_bounds() {
    let provider = r#"
        module archive.equalities;
        public type Measured is protocol { fn measure(&self)->Int; };
        public type Bucket<T> is { value:T, kept:Int };
        implement<T> Bucket<T> {
            public fn new(value:T)->Bucket<T> { Bucket { value, kept:0 } }
            public fn set_after(&mut self, value:T, depth:Int) where T:Measured {
                if depth > 0 { self.set_after(value, depth - 1); }
                else { self.kept = value.measure(); }
            }
            public fn accept<F:fn(Int)->Bool>(&mut self, pred:F) {
                if pred(self.kept) { self.kept = self.kept + 1; }
            }
            public fn total(&self)->Int { self.kept }
        }
    "#;
    let mut ast = parse(provider);
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path(OWNER);
    let failures = errors(&mut checker, provider);
    assert!(failures.is_empty(), "{failures:?}");
    checker.commit_resolved_call_targets(&mut ast);
    let image = VbcCodegen::with_config(CodegenConfig::new(OWNER))
        .collect_declaration_interface(&[&ast]).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&image).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let metadata = publish(&decoded).unwrap();
    let client = r#"
        module archive.client;
        mount archive.equalities.{Bucket, Measured};
        type Number is { value:Int };
        implement Measured for Number { fn measure(&self)->Int { self.value } }
        fn run()->Int {
            let mut first:Bucket<Number> = Bucket.new(Number{value:0});
            first.set_after(Number{value:72}, 2);
            first.accept(|n| n == 72);
            first.total()
        }
    "#;
    for eager in [false, true] {
        let failures = consumer_errors(&metadata, client, eager);
        assert!(failures.is_empty(), "eager={eager}: {failures:?}");
    }
}

#[test]
fn callback_and_implementation_bounds_cannot_publish_a_local_reference() {
    let callback = r#"
        module archive.equalities;
        type Shelf is { item:&Int };
        implement Shelf {
            fn install<F:fn(Int)->Bool>(&mut self, pred:F) {
                let element = 72;
                if pred(element) { self.item = &element; }
            }
        }
    "#;
    let implementation = r#"
        module archive.equalities;
        type Source is protocol { fn read(&self)->&Int; };
        type Shelf<G> is { current:G, item:&Int };
        implement<G> Shelf<G> {
            fn install(&mut self, incoming:G) where G:Source { self.item = incoming.read(); }
        }
    "#;
    for (source, binding) in [(callback, "element"), (implementation, "incoming")] {
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_current_module_path(OWNER);
        let failures = errors(&mut checker, source);
        assert!(failures.iter().any(|e| e.starts_with("E312 ") && e.contains(binding)), "{failures:?}");
    }
}
