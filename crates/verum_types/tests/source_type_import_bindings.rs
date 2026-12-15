//! Imported spellings select exact declaration owners without publishing homonyms.
use verum_ast::{FileId, ItemKind};
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::TypeChecker;

fn check(source: &str, providers: &[(&str, &str)]) -> List<Text> {
    check_in("cog", source, providers)
}

#[test]
fn range_operators_construct_the_declaring_record_under_shadowing() {
    let protocols = "public type Iterator is protocol { type Item; };
        public type IntoIterator is protocol { type Item; type IntoIter: Iterator<Item = Self.Item>; };
        public type Range<T> is { current: T, end: T, inclusive: Bool };
        implement Iterator for Range<Int> { type Item = Int; }
        implement<I: Iterator> IntoIterator for I { type Item = I.Item; type IntoIter = I; }";
    let providers = [
        ("core.base.iterator", protocols),
        ("other", "public type Range<T> is { public marker: T };"),
    ];
    let source = "mount core.base.iterator.{Range as Interval, Iterator, IntoIterator};
        mount other.Range;
        fn observe(bytes: &[Byte]) {}
        fn slice(bytes: &[Byte]) { observe(&bytes[1..]); observe(&bytes[0..=1]); }
        fn inclusive() -> Interval<Int> { 2..=5 }
        fn total() -> Int {
            let mut result = 0;
            for i in 0..2 { result += i; }
            for i in inclusive() { result += i; }
            result
        }";
    let errors = check(source, &providers);
    assert!(errors.is_empty(), "{errors:?}");
    let foreign = source.replace("fn inclusive() -> Interval<Int>", "fn inclusive() -> Range<Int>");
    assert!(!check(&foreign, &providers).is_empty(), "foreign Range captured the literal");
    for providers in [providers.as_slice(), &[]] {
        let errors = check("fn visit() { for x in true..false {} }", providers);
        assert!(!errors.is_empty(), "Boolean range iterated without a witness");
    }
}

fn check_in(owner: &str, source: &str, providers: &[(&str, &str)]) -> List<Text> {
    let mut registry = ModuleRegistry::new();
    for (owner, body) in providers.iter().chain(std::iter::once(&(owner, source))) {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = VerumParser::new()
            .parse_module_str(body, file)
            .expect("source grammar");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        let mut info = ModuleInfo::new(id, path, ast, file, (*body).into());
        info.exports = exports;
        registry.register(info);
    }
    let module = registry.get_by_path(owner).unwrap();
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_module_registry_direct(registry.clone());
    checker.set_current_module_path(owner);
    for item in &module.ast.items {
        if let ItemKind::Module(declaration) = &item.kind {
            checker.pre_register_module_public(declaration, owner);
        }
    }
    let mut errors: List<Text> = checker
        .prepare_module_declarations(&module.ast)
        .into_iter()
        .map(|error| format!("{error:?}").into())
        .collect();
    for item in &module.ast.items {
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
            .diagnostic_sources()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors
}

const RECORD_PROVIDERS: &[(&str, &str)] = &[
    (
        "providers.early",
        "public type Token is { public value: Int }; implement Token { public fn get(&self)->Int {self.value} }",
    ),
    (
        "providers.late",
        "public type Token is { public value: Bool }; implement Token { public fn get(&self)->Bool {self.value} }",
    ),
];

#[test]
fn file_module_declarations_select_static_members_in_their_own_namespace() {
    let providers = [
        ("cog.package.codec", "public type Packet is (); implement Packet {
            public fn size() -> Int { 7 }
            private fn secret() -> Int { 3 }
        }"),
        ("cog.other.codec", "public type Packet is (); implement Packet { public fn size() -> Bool { true } }"),
    ];
    let source = "public module codec; fn payload() -> Int { codec.Packet.size() }";
    let errors = check_in("cog.package", source, &providers);
    assert!(errors.is_empty(), "{errors:?}");
    let errors = check_in("cog.package", &source.replace("size()", "secret()"), &providers);
    assert!(errors.iter().any(|error| error.contains("MethodNotFound")
        && error.contains("cog.package.codec.Packet") && error.contains("secret")), "{errors:?}");
    let errors = check_in("cog.package", &source.replace("public module codec;", ""), &providers);
    assert!(!errors.is_empty(), "a registered file alone cannot introduce a local namespace");
    let errors = check_in("cog.package", &source.replace("payload()", "payload(codec: Bool)"), &providers);
    assert!(!errors.is_empty(), "a file namespace cannot capture a local value");
}

#[test]
fn an_imported_unit_type_owns_its_static_call_beside_a_variant_of_the_same_name() {
    let libraries = [
        ("providers.packet", "public type Packet is (); implement Packet {
            public fn encode(bytes: &[Byte]) -> Int { bytes.len() }
            fn secret() -> Int { 7 }
        }"),
        ("providers.spell", "public type Packet is (); implement Packet {
            public fn encode(bytes: &[Byte]) -> Bool { true }
        }"),
    ];
    let source = "mount providers.packet.Packet; type Kind is Packet | Empty;
        fn encode(kind: Kind, bytes: &[Byte]) -> Int {
            match kind { Kind.Packet => Packet.encode(bytes), Kind.Empty => 0 }
        }";
    let errors = check(source, &libraries);
    assert!(errors.is_empty(), "{errors:?}");
    let errors = check(&source.replace("Packet.encode(bytes)", "Packet.secret()"), &libraries);
    assert!(errors.iter().any(|error| error.contains("Visibility") && error.contains("secret")), "{errors:?}");
}
const MOUNTS: &[&str] = &[
    "mount providers.early.*; mount providers.late.Token as Second;",
    "mount providers.late.Token as Second; mount providers.early.*;",
    "mount providers.{early.*, late.Token as Second};",
    "mount providers.{late.Token as Second, early.*};",
    "mount providers.{early.*, late.{Token as Second}};",
    "mount providers.{late.{Token as Second}, early.*};",
];

#[test]
fn renamed_record_import_preserves_glob_type_in_both_orders() {
    for mount in MOUNTS {
        let source = format!(
            "{mount} fn first(value: Token)->Int {{value.value}} fn second(value: Second)->Bool {{value.value}}"
        );
        let errors = check(&source, RECORD_PROVIDERS);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn renamed_record_receivers_use_their_declared_implementations() {
    for mount in MOUNTS {
        let source = format!(
            "{mount} fn first(value: Token)->Int {{value.get()}} fn second(value: Second)->Bool {{value.get()}}"
        );
        let errors = check(&source, RECORD_PROVIDERS);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn renamed_record_cannot_accept_a_same_named_foreign_value() {
    let identical_shapes = [
        (
            "providers.early",
            "public type Token is { public value: Int };",
        ),
        (
            "providers.late",
            "public type Token is { public value: Int };",
        ),
    ];
    for providers in [RECORD_PROVIDERS, identical_shapes.as_slice()] {
        for mount in MOUNTS {
            let source = format!("{mount} fn wrong(value: Token)->Second {{value}}");
            let errors = check(&source, providers);
            assert!(
                errors.iter().any(|error| error.contains("Mismatch")),
                "{source}: {errors:?}"
            );
        }
    }
}

#[test]
fn renamed_variant_does_not_replace_the_root_declaration() {
    for mount in [
        "mount other.State as Foreign;",
        "mount other.{State as Foreign};",
    ] {
        for source in [
            format!(
                "public type State is | Cold | Warm; {mount} fn foreign()->Foreign {{Foreign.Hot}} fn probe()->State {{cog.State.Cold}}"
            ),
            format!(
                "{mount} public type State is | Cold | Warm; fn foreign()->Foreign {{Foreign.Hot}} fn probe()->State {{cog.State.Cold}}"
            ),
        ] {
            let errors = check(
                &source,
                &[("other", "public type State is | Hot | Cold(Int);")],
            );
            assert!(errors.is_empty(), "{source}: {errors:?}");
        }
    }
}

#[test]
fn renamed_variant_cannot_supply_a_missing_root_constructor() {
    let errors = check(
        "public type State is | Cold | Warm; mount other.{State as Foreign}; fn probe()->State {cog.State.Hot}",
        &[("other", "public type State is | Hot | Cold(Int);")],
    );
    assert!(
        errors
            .iter()
            .any(|error| error.contains("UnboundVariable") || error.contains("TypeNotFound")),
        "{errors:?}"
    );
}

#[test]
fn renamed_newtype_constructors_keep_owner_and_argument_contracts() {
    let providers = [
        ("providers.early", "public type Token is (Int);"),
        ("providers.late", "public type Token is (Bool);"),
    ];
    for mount in MOUNTS {
        for body in [
            "fn first()->Token {Token(7)} fn second()->Second {Second(true)}",
            "fn first()->Token {let make=Token; make(7)} fn second()->Second {let make=Second; make(true)}",
        ] {
            let source = format!("{mount} {body}");
            let errors = check(&source, &providers);
            assert!(errors.is_empty(), "{source}: {errors:?}");
        }
        let source = format!("{mount} fn wrong()->Second {{Second(7)}}");
        let errors = check(&source, &providers);
        assert!(
            errors.iter().any(|error| error.contains("Mismatch")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn a_renamed_import_does_not_mount_the_original_type_spelling() {
    for source in [
        "mount providers.late.Token as Second; fn probe(value: Token)->Second {value}",
        "mount providers.late.{Token as Second}; fn probe(value: Token)->Second {value}",
    ] {
        let errors = check(source, RECORD_PROVIDERS);
        assert!(
            errors.iter().any(|error| error.contains("TypeNotFound")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn undeclared_nominal_types_have_no_spelling_based_exemption() {
    for name in [
        "Token",
        "DateTime",
        "Resource",
        "Heap",
        "Box",
        "HashMap",
        "Arc",
        "Parser",
        "T",
        "Z",
        "UnlistedType",
    ] {
        let source = format!("fn identity(value: {name})->{name} {{value}}");
        let errors = check(&source, &[]);
        assert!(
            errors
                .iter()
                .any(|error| error.contains("TypeNotFound") && error.contains(name)),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn declared_names_and_real_primitives_remain_available() {
    for source in [
        "fn identity<T>(value:T)->T {value}",
        "fn primitives(value:Int, wide:UInt64, flag:Bool, text:Text)->Int {value}",
        "type Token is {value:Int}; fn identity(value:Token)->Token {value}",
        "mount provider.Token; fn identity(value:Token)->Token {value}",
        "mount provider.Token as Alias; fn identity(value:Alias)->Alias {value}",
    ] {
        let errors = check(
            source,
            &[("provider", "public type Token is {public value:Int};")],
        );
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn lazy_sum_load_retains_every_qualified_constructor_form() {
    let declaration = "public type Packet<T> is Idle | One(T) | Pair(Int, Bool) | Record { public value: Int };";
    let providers = [("provider", declaration)];
    for (mount, spelling) in [
        ("mount provider.Packet;", "Packet"),
        ("mount provider.Packet as Message;", "Message"),
        ("mount provider.{Packet as Message};", "Message"),
        ("mount provider.*;", "Packet"),
    ] {
        let source = format!(r#"
            {mount}
            fn idle()->{spelling}<Int> {{ provider.Packet.Idle }}
            fn one()->{spelling}<Int> {{ provider.Packet.One(7) }}
            fn pair()->{spelling}<Int> {{ provider.Packet.Pair(7, true) }}
            fn record()->{spelling}<Int> {{ provider.Packet.Record {{ value: 7 }} }}
            fn indirect()->{spelling}<Bool> {{ let make = provider.Packet.One; make(true) }}
        "#);
        let errors = check(&source, &providers);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
    let private = declaration.replace("public value", "value");
    let errors = check(
        "mount provider.Packet; fn record()->Packet<Int> { provider.Packet.Record { value: 7 } }",
        &[("provider", &private)],
    );
    assert!(errors.iter().any(|error| error.contains("Visibility") && error.contains("value")), "{errors:?}");
}

#[test]
fn imported_constructor_values_keep_their_construction_contract() {
    let providers = [("provider", "public type Packet<T> is Empty | Wrap(T);")];
    let common = "mount provider.{Packet, Wrap};
        fn apply<T, U, Make: fn(T) -> U>(value: T, make: Make) -> U { make(value) }";
    for expression in [
        "apply(value, Wrap)",
        "apply(value, Packet.Wrap)",
        "apply(value, provider.Packet.Wrap)",
        "let make = Wrap; apply(value, make)",
    ] {
        let source = format!("{common} fn package(value: Int) -> Packet<Int> {{ {expression} }}");
        let errors = check(&source, &providers);
        assert!(errors.is_empty(), "{expression}: {errors:?}");
    }
    let renamed = common.replace("Packet, Wrap", "Packet, Wrap as Pack");
    let errors = check(
        &format!("{renamed} fn package(value: Int) -> Packet<Int> {{ apply(value, Pack) }}"),
        &providers,
    );
    assert!(errors.is_empty(), "renamed constructor: {errors:?}");
    for body in [
        "fn reject(Wrap: async fn(Int) -> Packet<Int>) -> Packet<Int> { apply(1, Wrap) }",
        "fn foreign(value: Int) -> Packet<Int>;
         fn reject() -> Packet<Int> { let Wrap = foreign; apply(1, Wrap) }",
    ] {
        let errors = check(&format!("{common} {body}"), &providers);
        assert!(errors.iter().any(|error| error.contains("excludes {Async}")), "{body}: {errors:?}");
    }
    let private = [("provider", "public type Packet<T> is Empty | Wrap { hidden: T };")];
    let errors = check(
        &format!("{common} fn reject() -> Packet<Int> {{ apply(1, Wrap) }}"), &private,
    );
    assert!(errors.iter().any(|error| error.contains("Visibility") && error.contains("hidden")), "{errors:?}");
}

#[test]
fn namespace_qualified_tuple_constructors_keep_the_selected_owner() {
    let providers = [("provider", "public type Wrapped is (Int); public type Marker is ();")];
    for (mount, namespace) in [
        ("mount provider;", "provider"),
        ("mount provider as api;", "api"),
    ] {
        let source = format!(r#"
            {mount}
            mount provider.{{Wrapped, Marker}};
            fn wrapped()->Wrapped {{ {namespace}.Wrapped(7) }}
            fn marker()->Marker {{ {namespace}.Marker() }}
        "#);
        let errors = check(&source, &providers);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn namespace_constructor_parameters_are_fresh_and_declaration_owned() {
    for (mount, namespace) in [("mount provider;", "provider"), ("mount provider as api;", "api")] {
        let source = format!(r#"
            {mount} mount provider.Wrapped;
            fn integer()->Wrapped<Int> {{ {namespace}.Wrapped<Int>(7) }}
            fn boolean()->Wrapped<Bool> {{ {namespace}.Wrapped<Bool>(true) }}
        "#);
        let errors = check(&source, &[("provider", "public type Wrapped<T> is (T);")]);
        assert!(errors.is_empty(), "{source}: {errors:?}");
        let errors = check(&source.replace("Wrapped<Bool>(true)", "Wrapped<Int>(true)"), &[("provider", "public type Wrapped<T> is (T);")]);
        assert!(errors.iter().any(|error| error.contains("Mismatch")), "explicit constructor argument lost: {errors:?}");
    }
}

#[test]
fn local_tuple_constructor_retains_nominal_type_arguments() {
    let source = "type Wrapped<T> is (T); fn integer()->Wrapped<Int> { Wrapped<Int>(7) } fn boolean()->Wrapped<Bool> { Wrapped<Bool>(true) }";
    let errors = check(source, &[]);
    assert!(errors.is_empty(), "{errors:?}");
    let errors = check(&source.replace("Wrapped<Bool>(true)", "Wrapped<Int>(true)"), &[]);
    assert!(errors.iter().any(|error| error.contains("Mismatch")), "{errors:?}");
}

#[test]
fn constructor_calls_check_parameter_bounds_without_a_result_annotation() {
    let declarations = "type Allowed is protocol {}; type Good is {}; type Bad is {}; implement Allowed for Good {} type Wrapped<T: Allowed> is (T);";
    let valid = check(&format!("{declarations} fn good() {{let value=Wrapped(Good {{}});}}"), &[]);
    assert!(valid.is_empty(), "{valid:?}");
    let errors = check(&format!("{declarations} fn bad() {{let value=Wrapped(Bad {{}});}}"), &[]);
    assert!(!errors.is_empty(), "an inferred constructor cannot bypass its declaration bound");
}

#[test]
fn explicit_constructor_arguments_do_not_disable_value_arity_checks() {
    let declarations = "type Wrapped<T> is (T);";
    for expression in ["Wrapped<Int>()", "Wrapped<Int>(7, 8)"] {
        let errors = check(&format!("{declarations} fn bad()->Wrapped<Int> {{{expression}}}"), &[]);
        assert!(!errors.is_empty(), "constructor arity was not checked: {expression}");
    }
}

#[test]
fn inferred_generic_newtype_preserves_owned_scalar_result() {
    let source = "type Packed<T> is (T); fn copy_count(x:&Int)->Packed<Int> { Packed(*x) } fn owned()->Packed<Int> { let x=7; copy_count(&x) }";
    let errors = check(source, &[]);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn an_imported_record_extent_uses_its_own_private_constant() {
    let owner = "const Base:Int=2; const Width:Int=Base+1; public type Frame is {public data:[Int;Width]};";
    let provider = [("provider", owner)];
    let consumer = "mount provider.Frame; const Width:Int=7; fn payload(value:Frame)->[Int;3] {value.data}";
    let errors = check(consumer, &provider);
    assert!(errors.is_empty(), "{errors:?}");

    let wrong = check(&consumer.replace("->[Int;3]", "->[Int;7]"), &provider);
    assert!(wrong.iter().any(|error| error.contains("ConstMismatch")), "{wrong:?}");
    let private = check(
        "mount provider.Frame; fn invalid(value:Frame)->[Int;provider.Width] {value.data}",
        &provider,
    );
    assert!(private.iter().any(|error| error.contains("array length")), "{private:?}");
}

#[test]
fn an_invalid_declaring_extent_cannot_use_the_consumers_constant() {
    for declaration in [
        "", "const Width:Int=-1;", "const Width:Bool=true;",
        "const Width:Int=Width;", "const Width:Int=1/0;",
        "const Width:Int=9223372036854775807+1;",
    ] {
        let owner = format!("{declaration} public type Frame is {{public data:[Int;Width]}};");
        let consumer = "mount provider.Frame; const Width:Int=7; fn payload(value:Frame)->[Int;7] {value.data}";
        let errors = check(consumer, &[("provider", &owner)]);
        assert!(errors.iter().any(|error| error.contains("array length")), "{owner}: {errors:?}");
    }
}

#[test]
fn indexed_receiver_replacement_uses_the_selected_output_independently_of_the_key() {
    let declarations = r#"
        mount core.base.protocols.{Index, IndexMut};
        type Table<K, V> is { entry: V };
        implement<K,V> Index<K> for Table<K,V> {
            type Output = V;
            fn index(&self, key: K) -> &V { &self.entry }
        }
        implement<K,V> IndexMut<K> for Table<K,V> {
            fn index_mut(&mut self, key: K) -> &mut V { &mut self.entry }
        }
        implement<K,V> Table<K,V> {
            fn replace_at(&mut self, key: K, next: V) { self[key] = next; }
        }
        type linear Ticket is { id: Int };
    "#;
    let providers = [("core.base.protocols", r#"
        public type Index<K> is protocol { type Output; fn index(&self, key: K) -> &Self.Output; };
        public type IndexMut<K> is protocol extends Index<K> { fn index_mut(&mut self, key: K) -> &mut Self.Output; };
    "#)];
    let ok = check(&format!("{declarations} fn update(t: &mut Table<Int, Bool>) {{ t.replace_at(1, true); }}"), &providers);
    assert!(ok.is_empty(), "{ok:?}");
    let linear = check(&format!("{declarations} fn lose(t: &mut Table<Int, Ticket>, next: Ticket) {{ t.replace_at(1, next); }}"), &providers);
    assert!(linear.iter().any(|e| e.contains("overwrite") && e.contains("linear")), "{linear:?}");
}

#[test]
fn namespace_payloads_use_the_declaring_files_mount() {
    let library = [
        (
            "fixture.other",
            "public type Payload is { n: Int }; public type Wrapper<T> is { value: T };",
        ),
        ("fixture.foreign", "public type Payload is { n: Bool };"),
    ];
    for definition in [
        "public type Envelope is Empty | Data(api.Payload);",
        "public type Envelope is { item: api.Wrapper<api.Payload> };",
        "public type Envelope is api.Payload;",
    ] {
        let source = format!("mount fixture.other as api; {definition}");
        let errors = check(&source, &library);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
    let model = "mount fixture.other as api; public type Envelope is Empty | Data(api.Payload);";
    let deps = [library[0], library[1], ("fixture.model", model)];
    let valid = "mount fixture.foreign as api; mount fixture.model.Envelope;
        fn wrap(value: fixture.other.Payload) -> Envelope { Envelope.Data(value) }";
    let errors = check(valid, &deps);
    assert!(errors.is_empty(), "{errors:?}");
    let wrong = check(
        &valid.replace("fixture.other.Payload", "api.Payload"),
        &deps,
    );
    assert!(wrong.iter().any(|e| e.contains("Mismatch")), "{wrong:?}");
}

#[test]
fn missing_namespace_members_cannot_substitute_a_visible_leaf() {
    let library = [(
        "fixture.other",
        "public type Known is (); type Hidden is { n: Int };",
    )];
    for path in ["api.Absent", "api.nope.Known", "absent.Known"] {
        let source = format!(
            "mount fixture.other as api;
            public type Absent is {{ n: Int }}; public type Known is {{ n: Int }};
            public type Envelope is Empty | Data({path});"
        );
        let errors = check(&source, &library);
        assert!(
            errors.iter().any(|e| e.contains("TypeNotFound")),
            "{source}: {errors:?}"
        );
    }
    let private = check(
        "mount fixture.other as api; public type Envelope is { field: api.Hidden };",
        &library,
    );
    assert!(
        private.iter().any(|e| e.contains("Visibility")),
        "{private:?}"
    );
}

#[test]
fn a_namespace_mount_uses_the_selected_generic_storage_for_cycles() {
    for (field, finite) in [("T", false), ("&T", true)] {
        let provider = format!("public type Slot<T> is {{ item: {field} }};");
        let model = "mount fixture.other as api; public type Envelope is { item: api.Slot<Envelope> };";
        let errors = check(
            "mount fixture.model.Envelope; fn inspect(value: &Envelope) {}",
            &[("fixture.other", provider.as_str()), ("fixture.model", model)],
        );
        if finite {
            assert!(errors.is_empty(), "{field}: {errors:?}");
        } else {
            assert!(
                errors.iter().any(|error| error.contains("TypeCycle")),
                "{field}: {errors:?}"
            );
        }
    }
}
