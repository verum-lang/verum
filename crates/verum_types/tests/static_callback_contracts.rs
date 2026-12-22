//! A synchronous callback can diverge; it cannot suspend its caller.
use verum_common::{List, Text};
use verum_fast_parser::Parser;
use verum_types::TypeChecker;

fn errors(source: &str) -> List<Text> {
    errors_with_provider(source, None)
}

#[test]
fn imported_inherent_method_proves_the_domain_of_its_actual_receiver() {
    let provider = "module platform;
        public type Stamp is protocol { fn stamp(&self) -> Int; };
        public type Key is { tag: Int };
        public type Wrapped<T> is { value: T };
        implement Stamp for Key { fn stamp(&self) -> Int { self.tag } }
        implement<T: Stamp> Stamp for Wrapped<T> { fn stamp(&self) -> Int { self.value.stamp() } }
        public type Directory<K, V> is { first: K, payload: V, count: Int };
        implement<K: Stamp, V> Directory<K,V> { public fn count_items(&self) -> Int { self.count } }
        public type Measure is protocol { fn count_items(&self) -> Int; };
        implement<K: Stamp, V> Measure for Directory<K,V> { fn count_items(&self) -> Int { self.count } }";
    let accepted = errors_with_provider("mount platform.*;
        fn borrowed(d: &Directory<Key,Bool>) -> Int { d.count_items() }
        fn owned(d: Directory<Wrapped<Key>,Bool>) -> Int { d.count_items() }", Some(provider));
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = errors_with_provider("mount platform.*;
        type Unmarked is { tag: Int };
        fn rejected(d: &Directory<Unmarked,Bool>) -> Int { d.count_items() }", Some(provider));
    assert!(rejected.iter().any(|error| error.contains("Stamp")), "{rejected:?}");
}

#[test]
fn a_glob_import_keeps_the_selected_slice_method_body_for_callback_checking() {
    let consumer = "mount platform.*;
        fn compare() -> fn(&[Int])->Int { |items| items.measure() }";
    for (definition, accepted) in [("{ 73 }", true), ("{ later() }", false), (";", false)] {
        let provider = format!("module platform;
            async fn later()->Int {{ 73 }}
            implement<T> [T] {{ public fn measure(&self)->Int {definition} }}");
        let found = errors_with_provider(consumer, Some(&provider));
        if accepted {
            assert!(found.is_empty(), "{found:?}");
        } else {
            assert!(found.iter().any(|error| error.contains("excludes {Async}")), "{found:?}");
        }
    }
    let configured = r#"module platform;
        implement<T> [T] {
            @cfg(target_os = "unused") public async fn measure(&self)->Int { 19 }
            public fn measure(&self)->Int { 73 }
        }"#;
    let found = errors_with_provider(consumer, Some(configured));
    assert!(found.is_empty(), "{found:?}");
    let ambiguous = "module platform;
        implement<T> [T] { public fn measure(&self)->Int { 73 } }
        implement<T> [T] { public fn measure(&self)->Int { 19 } }";
    let found = errors_with_provider(consumer, Some(ambiguous));
    assert!(found.iter().any(|error| error.contains("AmbiguousName") && error.contains("measure")),
        "{found:?}");
}

#[test]
fn mutually_recursive_functions_can_be_used_as_synchronous_callbacks() {
    let source = "fn odd(n:Int)->Bool {if n<=0 {false} else {even(n-1)}}
        fn even(n:Int)->Bool {if n<=0 {true} else {odd(n-1)}}
        fn apply(predicate:fn(Int)->Bool,n:Int)->Bool {predicate(n)}
        fn run()->Bool {apply(even,10)}";
    let found = errors(source);
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn receiver_selects_its_inherent_method_independently_of_protocol_registration_order() {
    let inherent = "implement<T> Gauge<T> { fn reading(&self) -> Int { self.count } }";
    let protocol = "implement<T> Sample for Gauge<T> { fn reading(&self) -> Bool { true } }";
    for implementations in [format!("{inherent} {protocol}"), format!("{protocol} {inherent}")] {
        let declarations = format!("type Gauge<T> is {{ count: Int, item: T }};
            type Sample is protocol {{ fn reading(&self) -> Bool; }};
            {implementations}
            fn apply<F: fn()->Int>(f:F)->Int {{ f() }}");
        let errors_found = errors(&format!("{declarations}
            fn direct(g: &Gauge<Int>)->Int {{ apply(|| g.reading()) }}
            fn abstract_read<T:Sample>(g: &T)->Bool {{ g.reading() }}"));
        assert!(errors_found.is_empty(), "{implementations}: {errors_found:?}");
        let wrong = errors(&format!("{declarations}
            fn wrong(g: &Gauge<Int>)->Bool {{ g.reading() }}"));
        assert!(!wrong.is_empty(), "selected a protocol method on the concrete receiver");
    }
}

#[test]
fn a_slice_call_checks_the_exact_inherent_declaration_before_a_protocol() {
    let inherent = "implement<T> [T] { public fn reading(&self) -> Int { 73 } }";
    let protocol = "implement<T> Sample for [T] { fn reading(&self) -> Bool { true } }";
    for implementations in [format!("{inherent} {protocol}"), format!("{protocol} {inherent}")] {
        let declarations = format!("type Sample is protocol {{ fn reading(&self) -> Bool; }};
            {implementations}");
        let correct = errors(&format!("{declarations}
            fn read()->fn(&[Int])->Int {{ |items| items.reading() }}
            fn selected<T:Sample>(items:&T)->Bool {{ items.reading() }}"));
        assert!(correct.is_empty(), "{implementations}: {correct:?}");
        let wrong = errors(&format!("{declarations}
            fn wrong(items:&[Int])->Bool {{ items.reading() }}"));
        assert!(wrong.iter().any(|e| e.contains("Bool") && e.contains("Int")), "{wrong:?}");
    }
}

#[test]
fn a_slice_method_must_prove_its_own_callback_contract() {
    let consumer = "mount platform.*;
        fn read()->fn(&[Int])->Int { |items| items.reading() }";
    for (implementation, other, accepted) in [("73", "later()", true), ("later()", "17", false)] {
        let inherent = format!("implement<T> [T] {{ public fn reading(&self)->Int {{ {implementation} }} }}");
        let protocol = format!("implement<T> Sample for [T] {{ fn reading(&self)->Int {{ {other} }} }}");
        for pair in [format!("{inherent} {protocol}"), format!("{protocol} {inherent}")] {
            let provider = format!("module platform;
                public type Sample is protocol {{ fn reading(&self)->Int; }};
                async fn later()->Int {{ 19 }}
                {pair}");
            let found = errors_with_provider(consumer, Some(&provider));
            if accepted {
                assert!(found.is_empty(), "{pair}: {found:?}");
            } else {
                assert!(found.iter().any(|e| e.contains("excludes {Async}")), "{pair}: {found:?}");
            }
        }
    }
}

#[test]
fn scalar_receivers_select_their_declared_inherent_method_before_a_protocol_default() {
    let declarations = "type Measure is protocol { fn sample(self, other: Self) -> Bool { true } };
        implement Measure for Int {}
        implement Int { fn sample(self, other: Int) -> Int { if self < other {self} else {other} } }";
    let accepted = errors(&format!("{declarations}
        fn comparison() -> fn(Int,Int)->Int {{ |left,right| left.sample(right) }}
        fn abstract_sample<T:Measure>(left:T,right:T)->Bool {{ left.sample(right) }}"));
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = errors(&format!("{declarations}
        fn wrong(left:Int,right:Int)->Bool {{ left.sample(right) }}"));
    assert!(rejected.iter().any(|error| error.contains("Int") && error.contains("Bool")),
        "the default replaced a concrete inherent method: {rejected:?}");
}

#[test]
fn specialized_inherent_method_leaves_disjoint_protocol_dispatch_available() {
    let source = "type Gauge<T> is { item: T };
        type Sample is protocol { fn reading(&self) -> Bool; };
        implement Gauge<Int> { fn reading(&self) -> Int { self.item } }
        implement Sample for Gauge<Bool> { fn reading(&self) -> Bool { self.item } }
        fn integer(g: &Gauge<Int>)->Int { g.reading() }
        fn boolean(g: &Gauge<Bool>)->Bool { g.reading() }";
    let found = errors(source);
    assert!(found.is_empty(), "{found:?}");
    let absent = errors(&format!("{source} fn absent(g: &Gauge<Char>)->Int {{ g.reading() }}"));
    assert!(absent.iter().any(|error| error.contains("MethodNotFound")
        && error.contains("cog.Gauge<Char>") && error.contains("reading")), "{absent:?}");
}

fn errors_with_provider(source: &str, provider: Option<&str>) -> List<Text> {
    let ast = Parser::new(source).parse_module().unwrap();
    let mut checker = TypeChecker::new();
    checker.register_primitives();
    if let Some(provider) = provider {
        use verum_modules::{
            ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
        };
        let module = verum_fast_parser::FastParser::new()
            .parse_module_str(provider, verum_ast::FileId::new(1))
            .unwrap();
        let id = ModuleId::new(1);
        let path = ModulePath::from_str("platform");
        let mut info = ModuleInfo::new(
            id,
            path.clone(),
            module.clone(),
            module.file_id,
            provider.into(),
        );
        info.exports = extract_exports_from_module(&module, id, &path).unwrap();
        let mut registry = ModuleRegistry::new();
        registry.register(info);
        checker.set_module_registry_direct(registry);
    }
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&ast)
        .into_iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(format!("{error:?}").into());
        }
    }
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(
        checker
            .diagnostics()
            .iter()
            .filter(|diagnostic| diagnostic.is_error())
            .map(|diagnostic| Text::from(diagnostic.message())),
    );
    errors
}

#[test]
fn a_diverging_source_handler_remains_synchronous() {
    for source in [
        "fn stop() -> ! { loop {} } fn handler(value: Int) { stop(); } static mut HANDLER: fn(Int) = handler;",
        "static mut HANDLER: fn(Int) = handler; fn handler(value: Int) { stop(); } fn stop() -> ! { loop {} }",
        "extern \"C\" { fn stop() -> !; } fn handler(value: Int) { unsafe { stop(); } } static mut HANDLER: fn(Int) = handler;",
        "static mut HANDLER: fn(Int) = handler; fn handler(value: Int) { unsafe { stop(); } } extern \"C\" { fn stop() -> !; }",
    ] {
        let errors = errors(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn assigning_a_diverging_handler_preserves_the_storage_contract() {
    for source in [
        "static mut HANDLER: fn(Int) = stop; fn stop(value: Int) -> ! { loop {} }
         fn reset() { unsafe { HANDLER = stop; } }
         fn replace(handler: fn(Int)) { unsafe { HANDLER = handler; } }",
        "fn stop(value: Int) -> ! { loop {} } static mut HANDLER: fn(Int) = stop;
         fn replace(handler: fn(Int)) { unsafe { HANDLER = handler; } }",
    ] {
        let errors = errors(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn callable_assignment_uses_the_declared_type_of_every_place() {
    for (declarations, body) in [
        ("", "let mut value: fn(Int) = normal; value = stop; value = normal;"),
        ("type Holder is { handler: fn(Int) };",
         "let mut value = Holder { handler: normal }; value.handler = stop; value.handler = normal;"),
        ("type Holder is (fn(Int));",
         "let mut value = Holder(normal); value.0 = stop; value.0 = normal;"),
        ("", "let mut value: (fn(Int), Int) = (normal, 7); value.0 = stop; value.0 = normal;"),
        ("", "let mut value: [fn(Int); 1] = [normal]; value[0] = stop; value[0] = normal;"),
        ("", "let mut value: fn(Int) = normal; let reference = &mut value; *reference = stop; *reference = normal;"),
    ] {
        let source = format!("{declarations} fn normal(value: Int) {{}}
            fn stop(value: Int) -> ! {{ loop {{}} }} fn probe() {{ {body} }}");
        let errors = errors(&source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn assignment_preserves_callables_reference_permissions_and_literal_bounds() {
    for source in [
        "fn stop(value: Int) -> ! { loop {} } fn normal(value: Int) {}
         fn bad() { let mut callback: fn(Int) -> ! = stop; callback = normal; }",
        "fn normal(value: Int) {} async fn pending(value: Int) {}
         fn bad() { let mut callback: fn(Int) = normal; callback = pending; }",
        "fn normal(value: Int) {} fn wrong(value: Bool) {}
         fn bad() { let mut callback: fn(Int) = normal; callback = wrong; }",
        "fn normal(value: Int) {} fn stop(value: Int) -> ! { loop {} }
         fn bad() { let mut callback: fn(Int) = normal; let reference = &callback; *reference = stop; }",
        "fn bad() { let mut byte: Byte = 0; byte = 300; }",
        "type Holder is { byte: Byte }; fn bad() { let mut value = Holder { byte: 0 }; value.byte = 300; }",
    ] {
        assert!(!errors(source).is_empty(), "invalid assignment accepted: {source}");
    }
}

#[test]
fn imported_factories_and_qualified_helpers_preserve_synchronous_bounds() {
    let source = "mount platform.inspect;
        static mut HANDLER: fn() = handler;
        fn handler() { inspect(); }";
    for provider in [
        "public type Outcome<T> is Value(T); public fn inspect() -> Outcome<Int> { Outcome.Value(7) }",
        "public type Error is { public code: Int }; implement Error { public fn create(code: Int) -> Error { Error { code: code } } } public fn inspect() -> Error { Error.create(7) }",
        "public fn message(code: Int) -> Int { code + 1 } public fn inspect() -> Int { platform.message(7) }",
    ] {
        let accepted = errors_with_provider(source, Some(provider));
        assert!(accepted.is_empty(), "{provider}: {accepted:?}");
    }
    let provider = "public type Outcome<T> is Value(T) | Failed(Int);
        public type Error is { public code: Int };
        implement Error { public fn create(code: Int) -> Error { Error { code: code } } }
        extern \"C\" { fn read_value() -> Int; }
        public fn message(code: Int) -> Int { code + 1 }
        public fn inspect() -> Outcome<Error> {
            let code = unsafe { read_value() };
            if code < 0 { Outcome.Failed(platform.message(code)) }
            else { Outcome.Value(Error.create(code)) }
        }";
    let accepted = errors_with_provider(source, Some(provider));
    assert!(accepted.is_empty(), "{accepted:?}");
    for changed in [provider.replace("public fn message", "public async fn message"),
                    provider.replace("public fn create", "public async fn create")] {
        let rejected = errors_with_provider(source, Some(&changed));
        assert!(!rejected.is_empty(), "suspending factory/helper supplied false evidence");
    }
}

#[test]
fn source_contracts_cannot_bypass_shadowing_or_opaque_factories() {
    let source = "mount platform.inspect; static mut HANDLER: fn() = handler;
                  fn handler() { inspect(); }";
    for provider in [
        "public type Error is {}; implement Error { public fn create() -> Error; }
         public fn inspect() -> Error { Error.create() }",
        "public type Error is {}; implement Error { public async fn create() -> Error { Error {} } }
         public fn inspect() -> Error { Error.create() }",
        "type Receiver is {}; implement Receiver { async fn message(&self) -> Int { 7 } }
         static platform: Receiver = Receiver {}; public fn message() -> Int { 7 }
         public fn inspect() -> Int { platform.message() }",
        "type Receiver is {}; implement Receiver { async fn message(&self) -> Int { 7 } }
         public fn message() -> Int { 7 }
         public fn inspect() -> Int { let platform = Receiver {}; platform.message() }",
        "public type Error is {}; implement Error { public fn create() -> Error { Error {} } }
         public fn inspect() -> Error { let Error = async || Error {}; Error() }",
        "public type Event is Value(Int);
         public fn inspect() -> Event { Event.Value(pending()) } async fn pending() -> Int { 7 }",
    ] {
        assert!(!errors_with_provider(source, Some(provider)).is_empty(), "{provider}");
    }
}

#[test]
fn intrinsic_declarations_propagate_the_selected_lowering_bound() {
    for provider in [
        "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text) -> Int;",
        "public fn inspect(value: &Text) -> Int { @intrinsic(\"text_byte_len\", value) }",
        "@intrinsic(\"text_as_bytes\") fn bytes(value: &Text) -> &[Byte];
         public fn inspect(value: &Text) -> Int { let data = bytes(value); 7 }",
    ] {
        for source in [
            "mount platform.inspect; fn handler(value: &Text) { inspect(value); }
             static mut HANDLER: fn(&Text) = handler;",
            "mount platform.inspect as measure; static mut HANDLER: fn(&Text) = handler;
             fn handler(value: &Text) { measure(value); }",
        ] {
            let accepted = errors_with_provider(source, Some(provider));
            assert!(accepted.is_empty(), "{provider}: {source}: {accepted:?}");
        }
    }
}

#[test]
fn pure_observation_uses_the_imported_text_length_operation() {
    let caller =
        "mount platform.inspect as measure; pure fn probe(value: &Text) -> Int { measure(value) }";
    let declaration = "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text) -> Int;";
    let accepted = errors_with_provider(caller, Some(declaration));
    assert!(accepted.is_empty(), "{accepted:?}");
    for provider in [
        "public fn inspect(value: &Text) -> Int;",
        "@intrinsic(\"missing_operation\") public pure fn inspect(value: &Text) -> Int;",
        "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text) -> Int { opaque(value) }
         fn opaque(value: &Text) -> Int;",
        "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text = other()) -> Int;
         fn other() -> &Text;",
    ] {
        let rejected = errors_with_provider(caller, Some(provider));
        assert!(
            rejected.iter().any(|error| error.contains("ImpurePureFunction")),
            "{provider}: {rejected:?}"
        );
    }
}

#[test]
fn forward_import_contracts_obey_source_cfg_selection() {
    let provider = "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text) -> Int;
                    public async fn pending(value: &Text) -> Int { 7 }";
    let accepted = errors_with_provider(
        "mount platform.inspect as measure;
         @cfg(target_os = \"unselected\") mount platform.pending as measure;
         static mut HANDLER: fn(&Text) = handler;
         fn handler(value: &Text) { measure(value); }", Some(provider));
    assert!(accepted.is_empty(), "{accepted:?}");
    let rejected = errors_with_provider(
        "@cfg(target_os = \"unselected\") mount platform.inspect as measure;
         mount platform.pending as measure;
         static mut HANDLER: fn(&Text) = handler;
         fn handler(value: &Text) { measure(value); }", Some(provider));
    assert!(!rejected.is_empty(), "excluded synchronous alias supplied evidence");
}

#[test]
fn intrinsic_hints_and_annotations_cannot_fabricate_callable_evidence() {
    for provider in [
        // Registration and a Pure optimizer hint alone do not certify a bound.
        "@intrinsic(\"text_parse_int\") public fn inspect(value: &Text) -> Int;",
        "@intrinsic(\"missing_operation\") public fn inspect(value: &Text) -> Int;",
        "public fn inspect(value: &Text) -> Int;",
        "fn text_byte_len(value: &Text) -> Int;
         public fn inspect(value: &Text) -> Int { text_byte_len(value) }",
        "@intrinsic(\"text_byte_len\") public fn inspect(value: &Text) -> Int { pending() }
         async fn pending() -> Int { 7 }",
    ] {
        let source = "mount platform.inspect; fn handler(value: &Text) { inspect(value); }
                      static mut HANDLER: fn(&Text) = handler;";
        assert!(!errors_with_provider(source, Some(provider)).is_empty(), "{provider}");
    }
    let source = "@intrinsic(\"text_as_bytes\") fn bytes(value: &Text) -> &[Byte];
                  pure fn inspect(value: &Text) -> Int { let data = bytes(value); 7 }";
    // This view has a proved finite footprint. Pure functions allow
    // deterministic allocation and failure during value construction.
    let accepted = errors(source);
    assert!(accepted.is_empty(), "{accepted:?}");
    let mutation = r#"
        @intrinsic("atomic_store_u8") fn write_address(ptr:*mut UInt8,value:UInt8,order:UInt8);
        pure fn inspect(ptr:*mut UInt8,value:UInt8,order:UInt8) { write_address(ptr,value,order); }
    "#;
    let rejected = errors(mutation);
    assert!(rejected.iter().any(|error| error.contains("ImpurePureFunction") || error.contains("pure function")),
        "a synchronous store cannot satisfy a pure contract: {rejected:?}");
}

#[test]
fn an_async_handler_cannot_be_installed_as_a_synchronous_callback() {
    for source in [
        "async fn handler(value: Int) {} static mut HANDLER: fn(Int) = handler;",
        "static mut HANDLER: fn(Int) = handler; fn handler(value: Int) { pending(); } async fn pending() {}",
        "static mut HANDLER: fn(Int) = handler; fn handler(value: Int) { let stop = async || {}; stop(); } fn stop() {}",
        "fn opaque_handler(value: Int); static mut HANDLER: fn(Int) = opaque_handler;",
    ] {
        assert!(
            !errors(source).is_empty(),
            "unknown or suspending callback accepted: {source}"
        );
    }
}

#[test]
fn a_foreign_abi_does_not_establish_purity() {
    let source =
        "extern \"C\" { fn sample() -> Int; } pure fn result() -> Int { unsafe { sample() } }";
    let errors = errors(source);
    assert!(
        errors
            .iter()
            .any(|error| error.contains("ImpurePureFunction")),
        "foreign purity fabricated: {errors:?}"
    );
}

#[test]
fn imported_foreign_callbacks_retain_the_declared_abi() {
    let source = "mount platform.sample as read_value;
        fn apply(f: fn(Int) -> Int) -> Int { f(7) }
        fn result() -> Int { apply(read_value) }";
    let errors = errors_with_provider(
        source,
        Some("extern \"C\" { public fn sample(value: Int) -> Int; }"),
    );
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn checked_method_contracts_reach_static_and_instance_callers() {
    for source in [
        "type Event is Value(Int); type Device is ();
         fn apply(f: fn(Int) -> Event) -> Event { f(7) }
         implement Device { fn package(value: Int) -> Event { Event.Value(value) } }
         fn result() -> Event { apply(|value| Device.package(value)) }",
        "type Event is Value(Int); type Device is ();
         implement Device { fn package(value: Int) -> Event { Event.Value(value) } }
         static mut CALLBACK: fn(Int) -> Event = Device.package;",
        "type Event is Value(Int); type Device is ();
         fn apply(f: fn(Int) -> Event) -> Event { f(7) }
         implement Device { fn package(&self, value: Int) -> Event { Event.Value(value) } }
         fn result(device: &Device) -> Event { apply(|value| device.package(value)) }",
        "type Event is Value(Int); type Device is ();
         type Encode is protocol { fn package(&self, value: Int) -> Event; };
         fn apply(f: fn(Int) -> Event) -> Event { f(7) }
         implement Encode for Device { fn package(&self, value: Int) -> Event { Event.Value(value) } }
         fn result(device: &Device) -> Event { apply(|value| device.package(value)) }",
        "type Device<T> is (); type Event<T> is Value(T);
         fn apply(f: fn(Int) -> Event<Int>) -> Event<Int> { f(7) }
         implement<T> Device<T> { fn package(value: T) -> Event<T> { Event.Value(value) } }
         fn result() -> Event<Int> { apply(|value| Device.package(value)) }",
    ] {
        let accepted = errors(source);
        assert!(accepted.is_empty(), "{source}: {accepted:?}");
    }
}

#[test]
fn checked_method_contracts_do_not_leak_to_sibling_owners() {
    for marker in ["async ", ""] {
        let body = if marker.is_empty() {
            "@intrinsic(\"GPU_SET_DEVICE\", value); Event.Value(value)"
        } else { "Event.Value(value)" };
        let source = format!(
            "type Event is Value(Int); type First is (); type Second is ();
             fn apply(f: fn(Int) -> Event) -> Event {{ f(7) }}
             implement Second {{ {marker}fn package(value: Int) -> Event {{ {body} }} }}
             implement First {{ fn package(value: Int) -> Event {{ Event.Value(value) }} }}
             fn result() -> Event {{ apply(|value| Second.package(value)) }}"
        );
        let first = errors(&source.replace("Second.package(value)", "First.package(value)"));
        assert!(first.is_empty(), "the selected synchronous sibling: {first:?}");
        let rejected = errors(&source);
        assert!(rejected.iter().any(|error| {
            let message = error.to_lowercase();
            message.contains("mismatch") && message.contains("async")
        }), "the unproved sibling must fail its callback contract: {source}: {rejected:?}");
    }
}

#[test]
fn typed_atomic_store_can_run_in_a_synchronous_callback() {
    let declarations = r#"
        @intrinsic("atomic_store_u8") fn publish(ptr:*mut UInt8,value:UInt8,order:UInt8);
        fn accept(callback:fn(*mut UInt8,UInt8,UInt8)) {}
    "#;
    let sync = format!("{declarations} fn install() {{ accept(|p,v,o| publish(p,v,o)); }}");
    let found = errors(&sync);
    assert!(found.is_empty(), "{found:?}");
    let suspending = format!("{declarations} async fn publish_later(p:*mut UInt8,v:UInt8,o:UInt8) {{ publish(p,v,o); }} fn install() {{ accept(publish_later); }}");
    let found = errors(&suspending);
    assert!(found.iter().any(|error| error.contains("Async") || error.contains("async")), "{found:?}");
}

#[test]
fn a_mounted_zero_result_intrinsic_keeps_unit_at_a_discarded_call() {
    let consumer = "mount platform.publish;
        fn accept(callback:fn(*mut UInt32)->*mut UInt32) {}
        fn write(address:*mut UInt32)->*mut UInt32 { publish(address,2,0); address }
        fn install() { accept(write); }";
    let store = r#"@intrinsic("atomic_store_u32")
        public fn publish(address:*mut UInt32,value:UInt32,order:UInt8);"#;
    let found = errors_with_provider(consumer, Some(store));
    assert!(found.is_empty(), "{found:?}");
    let release = r#"@intrinsic("cbgr_deallocate") public unsafe fn release(address:Int);"#;
    let free = "mount platform.release;
        fn accept(callback:fn(Int)->Int) {}
        fn free(address:Int)->Int { unsafe { release(address); } address }
        fn install() { accept(free); }";
    let found = errors_with_provider(free, Some(release));
    assert!(found.is_empty(), "{found:?}");
    let revoke = r#"@intrinsic("cbgr_invalidate") public unsafe fn revoke(address:Int);"#;
    let invalidate = "mount platform.revoke;
        fn accept(callback:fn(Int)->Int) {}
        fn expire(address:Int)->Int { unsafe { revoke(address); } address }
        fn install() { accept(expire); }";
    let found = errors_with_provider(invalidate, Some(revoke));
    assert!(found.is_empty(), "{found:?}");

    let wrong = "mount platform.publish;
        fn word(address:*mut UInt32)->UInt32 { publish(address,2,0) }";
    assert!(!errors_with_provider(wrong, Some(store)).is_empty());
    for rejected in [
        r#"@intrinsic("missing_operation")
            public fn publish(address:*mut UInt32,value:UInt32,order:UInt8);"#,
        "public async fn publish(address:*mut UInt32,value:UInt32,order:UInt8) {}",
    ] {
        let found = errors_with_provider(consumer, Some(rejected));
        assert!(found.iter().any(|error| error.contains("Async")), "{rejected}: {found:?}");
    }
}

#[test]
fn constructing_a_raw_slice_preserves_a_synchronous_callback_contract() {
    let declarations = r#"
        @intrinsic("slice_from_raw_parts") unsafe fn borrowed(p:*const Byte,n:USize)->&[Byte];
        fn accept(callback:fn(*const Byte,USize)) {}
    "#;
    let sync = format!("{declarations} fn install() {{ accept(|p,n| {{ unsafe {{ borrowed(p,n); }} }}); }}");
    let accepted = errors(&sync);
    assert!(accepted.is_empty(), "{accepted:?}");
    let suspending = format!("{declarations} async fn later() {{}} fn install() {{
        accept(|p,n| {{ unsafe {{ borrowed(p,n); }} later(); }}); }}");
    let rejected = errors(&suspending);
    assert!(rejected.iter().any(|error| error.contains("Async")), "{rejected:?}");
}

#[test]
fn a_source_factory_alias_preserves_the_selected_declarations_contract() {
    let consumer = "mount platform.inspect; static mut HANDLER: fn() = handler;
                    fn handler() { inspect(); }";
    let provider = "public type Outcome is { code: Int };
        type First is Outcome; type Alias is First;
        implement Outcome { public fn create() -> Outcome { Outcome { code: 7 } } }
        public fn inspect() -> Outcome { Alias.create() }";
    let accepted = errors_with_provider(consumer, Some(provider));
    assert!(accepted.is_empty(), "synchronous alias factory: {accepted:?}");
    for rejected in [
        provider.replace("public fn create", "public async fn create"),
        provider.replace("public fn inspect", "implement Alias { public async fn create() -> Outcome { loop {} } }
            public fn inspect"),
        provider.replace("public fn create() -> Outcome { Outcome { code: 7 } }",
                         "public fn create() -> Outcome;"),
        provider.replace("type First is Outcome", "type First is Alias"),
        provider.replace("type First is Outcome", "type First is UnknownOwner"),
    ] {
        assert!(!errors_with_provider(consumer, Some(&rejected)).is_empty(),
            "unproved source contract accepted: {rejected}");
    }
}
