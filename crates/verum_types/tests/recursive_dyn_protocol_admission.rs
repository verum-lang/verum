use verum_ast::FileId;
use verum_fast_parser::FastParser;
use verum_types::TypeChecker;
fn errors(source: &str) -> Vec<String> {
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(7))
        .unwrap();
    let mut c = TypeChecker::new();
    c.register_primitives();
    c.set_current_cog("fixture");
    c.set_current_module_path("fixture.owner");
    let mut errors = c
        .prepare_module_declarations(&ast)
        .into_iter()
        .map(|e| format!("{e:?}"))
        .collect::<Vec<_>>();
    for item in &ast.items {
        if let Err(e) = c.check_item(item) {
            errors.push(format!("{e:?}"));
        }
    }
    errors.extend(c.take_deferred_errors().iter().map(|e| format!("{e:?}")));
    errors.extend(
        c.diagnostics()
            .iter()
            .filter(|d| d.is_error())
            .map(|d| format!("{d:?}")),
    );
    errors
}
fn good(source: &str) {
    let e = errors(source);
    assert!(e.is_empty(), "{source}\n{e:#?}");
}
fn unsafe_dyn(source: &str) {
    let e = errors(source);
    assert!(
        e.iter().any(|e| e.contains("not object-safe")),
        "wrong refusal: {e:#?}"
    );
}
fn bad(source: &str) {
    assert!(
        !errors(source).is_empty(),
        "accepted unproved source: {source}"
    );
}
fn imported(source: &str, provider: &str, extra: Option<&str>) -> Vec<String> {
    use verum_modules::{
        ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    };
    let mut c = TypeChecker::new();
    c.register_primitives();
    c.set_current_cog("fixture");
    c.set_current_module_path("fixture.main");
    let mut registry = ModuleRegistry::new();
    let mut sources = vec![("fixture.lib", provider), ("fixture.main", source)];
    if let Some(extra) = extra {
        sources.push(("fixture.foreign", extra));
    }
    for (i, (owner, source)) in sources.iter().enumerate() {
        let ast = FastParser::new()
            .parse_module_str(source, FileId::new(i as u32))
            .unwrap();
        let id = ModuleId::new(i as u32);
        let path = ModulePath::from_str(owner);
        let mut info =
            ModuleInfo::new(id, path.clone(), ast.clone(), ast.file_id, (*source).into());
        info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
        registry.register(info);
    }
    c.set_module_registry_direct(registry.clone());
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(1))
        .unwrap();
    let mut errors = c.prepare_module_declarations(&ast);
    for item in &ast.items {
        if let Err(error) = c.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(c.take_deferred_errors());
    errors.iter().map(ToString::to_string)
        .chain(c.diagnostic_sources().iter().map(ToString::to_string)).collect()
}

#[test]
fn recursive_dyn_source_header_is_completed() {
    good("type Recursive is protocol { fn next(&self)->&dyn Recursive; };");
}
#[test]
fn recursive_dyn_import_header_is_completed() {
    let e = imported(
        "mount fixture.lib.Recursive;",
        "public type Recursive is protocol { fn next(&self)->&dyn Recursive; };",
        None,
    );
    assert!(e.is_empty(), "{e:#?}");
}
#[test]
fn recursive_dyn_late_generic_method_is_rejected() {
    unsafe_dyn(
        "type Recursive is protocol {fn next(&self)->&dyn Recursive; fn transform<T>(&self,value:T)->T;};",
    );
}
#[test]
fn recursive_dyn_early_generic_method_is_rejected() {
    unsafe_dyn(
        "type Recursive is protocol {fn transform<T>(&self,value:T)->T; fn next(&self)->&dyn Recursive;};",
    );
}
#[test]
fn recursive_dyn_static_method_is_rejected() {
    unsafe_dyn("type Recursive is protocol {fn next(&self)->&dyn Recursive; fn create()->Int;};");
}
#[test]
fn recursive_dyn_self_result_is_rejected() {
    unsafe_dyn(
        "type Recursive is protocol {fn next(&self)->&dyn Recursive; fn copy(&self)->Self;};",
    );
}
#[test]
fn foreign_same_leaf_record_cannot_supply_pending_protocol() {
    let e = imported(
        "mount fixture.lib.Recursive;",
        "mount fixture.foreign.Recursive as Foreign; public type Recursive is protocol { fn next(&self)->&dyn Foreign; };",
        Some("public type Recursive is {value:Int};"),
    );
    assert!(!e.is_empty(), "foreign record admitted as dyn protocol");
}
#[test]
fn missing_dyn_bound_is_rejected() {
    bad("type Recursive is protocol {fn next(&self)->&dyn Missing;};");
}
#[test]
fn mutually_recursive_imported_dyn_headers_are_completed() {
    let e = imported(
        "mount fixture.lib.First;",
        "public type First is protocol {fn next(&self)->&dyn Second;}; public type Second is protocol {fn next(&self)->&dyn First;};",
        None,
    );
    assert!(e.is_empty(), "{e:#?}");
}
#[test]
fn mutually_recursive_unsafe_import_is_rejected() {
    let e = imported(
        "mount fixture.lib.First;",
        "public type First is protocol {fn next(&self)->&dyn Second;fn generic<T>(&self,x:T)->T;}; public type Second is protocol {fn next(&self)->&dyn First;};",
        None,
    );
    assert!(
        e.iter().any(|e| e.contains("not object-safe")),
        "wrong refusal: {e:#?}"
    );
}

#[test]
fn recursive_by_value_receiver_is_rejected() {
    unsafe_dyn("type Recursive is protocol {fn next(&self)->&dyn Recursive;fn consume(self);};");
}
#[test]
fn foreign_same_leaf_unsafe_protocol_cannot_borrow_current_header() {
    let e = imported(
        "mount fixture.lib.Recursive;",
        "mount fixture.foreign.Recursive as Foreign; public type Recursive is protocol {fn next(&self)->&dyn Foreign;};",
        Some("public type Recursive is protocol {fn create()->Int;};"),
    );
    assert!(
        e.iter().any(|e| e.contains("not object-safe")),
        "wrong refusal: {e:#?}"
    );
}
#[test]
fn failed_recursive_group_does_not_publish_or_cache_either_protocol() {
    use verum_modules::{
        ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    };
    let source = "public type First is protocol {fn next(&self)->&dyn Second;fn generic<T>(&self,x:T)->T;}; public type Second is protocol {fn next(&self)->&dyn First;};";
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(9))
        .unwrap();
    let path = ModulePath::from_str("fixture.lib");
    let id = ModuleId::new(9);
    let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), ast.file_id, source.into());
    info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut registry = ModuleRegistry::new();
    registry.register(info);
    let mut c = TypeChecker::new();
    c.register_primitives();
    c.set_current_cog("fixture");
    c.set_module_registry_direct(registry);
    for _ in 0..2 {
        let before = c.diagnostic_sources().len();
        c.register_module_protocols(&ast, "fixture.lib");
        assert!(
            c.diagnostic_sources().len() > before,
            "failed group cached as complete"
        );
        for name in ["fixture.lib.First", "fixture.lib.Second"] {
            assert!(
                c.protocol_checker
                    .read()
                    .get_protocol_definition(name)
                    .is_none(),
                "unsafe recursive group published {name}"
            );
        }
    }
}

#[test]
fn imported_recursive_protocol_rename_keeps_defining_owner() {
    let e = imported(
        "mount fixture.lib.Recursive as Renamed;",
        "public type Recursive is protocol {fn next(&self)->&dyn Recursive;};",
        None,
    );
    assert!(e.is_empty(), "{e:#?}");
}
fn replay(source: &str) -> TypeChecker {
    use std::sync::Arc;
    use verum_common::List;
    use verum_types::core_metadata::*;
    let ast = FastParser::new()
        .parse_module_str(source, FileId::new(12))
        .unwrap();
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    for item in &ast.items {
        let verum_ast::ItemKind::Type(declaration) = &item.kind else {
            panic!("type declaration")
        };
        let name = declaration.name.name.clone();
        let descriptor = TypeDescriptor {
            source_declaration: verum_ast::source_signature::source_type_declaration(declaration)
                .unwrap(),
            name: name.clone(),
            module_path: "owner".into(),
            origin_module_path: None,
            generic_params: List::new(),
            kind: TypeDescriptorKind::Protocol {
                super_protocols: List::new(),
                associated_types: List::new(),
                required_methods: List::new(),
                default_methods: List::new(),
            },
            size: None,
            alignment: None,
            methods: List::new(),
            implements: List::new(),
            decl_span: None,
            is_public: true,
            is_transparent_wrapper: false,
            resource_discipline: verum_common::ResourceDiscipline::Unrestricted,
        };
        let key: verum_common::Text = format!("owner.{name}").into();
        metadata.type_declaration_order.push(key.clone());
        metadata.types.insert(key, descriptor);
    }
    let decoded = decode_metadata(&encode_metadata(&metadata).unwrap()).unwrap();
    TypeChecker::new_with_core_eager(Arc::new(decoded))
}
#[test]
fn recursive_source_sidecar_replays_complete_dyn_header() {
    let mut c = replay("type Recursive is protocol {fn next(&self)->&dyn Recursive;};");
    assert!(c.take_deferred_errors().is_empty());
    assert!(c.diagnostic_sources().is_empty());
    let registry = c.protocol_checker.read();
    let protocol = registry
        .get_protocol_definition("owner.Recursive")
        .expect("complete source protocol");
    assert!(registry.check_object_safety(&protocol.name).is_ok());
    let verum_types::Type::Function { return_type, .. } =
        &protocol.methods.get(&"next".into()).unwrap().ty
    else {
        panic!("function")
    };
    let verum_types::Type::Reference { inner, .. } = return_type.as_ref() else {
        panic!("reference {return_type:?}")
    };
    let verum_types::Type::DynProtocol { bounds, .. } = inner.as_ref() else {
        panic!("dyn result")
    };
    assert_eq!(bounds.as_slice(), &[verum_types::protocol::ProtocolBound::object("owner.Recursive")]);
}
#[test]
fn unsafe_recursive_source_sidecar_never_publishes() {
    let mut c = replay(
        "type Recursive is protocol {fn next(&self)->&dyn Recursive;fn generic<T>(&self,x:T)->T;};",
    );
    let e = c
        .take_deferred_errors()
        .iter()
        .map(ToString::to_string)
        .chain(c.diagnostic_sources().iter().map(ToString::to_string))
        .collect::<Vec<_>>();
    assert!(
        e.iter().any(|e| e.contains("not object-safe")),
        "wrong refusal: {e:#?}"
    );
    assert!(
        c.protocol_checker
            .read()
            .get_protocol_definition("owner.Recursive")
            .is_none()
    );
}

#[test]
fn foreign_safe_protocol_does_not_impose_dyn_on_current_header() {
    let e = imported(
        "mount fixture.lib.Recursive;",
        "mount fixture.foreign.Recursive as Foreign; public type Recursive is protocol {fn next(&self)->&dyn Foreign;fn create()->Int;};",
        Some("public type Recursive is protocol {fn read(&self)->Int;};"),
    );
    assert!(
        e.is_empty(),
        "wrong owner acquired object-safety obligation: {e:#?}"
    );
}

#[test]
fn packaging_a_protocol_requires_implementation_evidence() {
    let declarations = "
        type Sink is protocol { fn put(&mut self, n: Int); };
        type Other is protocol { fn tag(&self) -> Int; };
        type Log is { last: Int };
        type Wrong is { last: Int };
        implement Sink for Log { fn put(&mut self, n: Int) { self.last = n; } }
    ";
    for protocol in ["dyn Sink", "Sink"] {
        let signature = format!("{declarations} fn write(s: &mut {protocol}) {{ s.put(37); }}");
        good(&format!("{signature} fn route(s: &mut Log) {{ write(s); }}"));
        good(&format!("{signature} fn route<T: Sink>(s: &mut T) {{ write(s); }}"));
        bad(&format!("{signature} fn route(s: &mut Wrong) {{ write(s); }}"));
        bad(&format!("{signature} fn route<T>(s: &mut T) {{ write(s); }}"));
        bad(&format!("{signature} fn immutable(s: &Log) {{ write(s); }}"));
    }
    good(&format!("{declarations} fn erase(s: &Log) -> &dyn Sink {{ s as &dyn Sink }}"));
    bad(&format!("{declarations} fn erase(s: &Wrong) -> &dyn Sink {{ s as &dyn Sink }}"));
    bad(&format!("{declarations} fn erase(s: &dyn Sink) -> &Log {{ s as &Log }}"));
    bad(&format!("{declarations} fn both(s: &Log) -> &dyn Sink + Other {{ s }}"));
}

#[test]
fn erasure_preserves_declared_associated_equalities() {
    let declarations = "
        type Source is protocol { type Item; fn read(&self) -> Int; };
        type Log is { last: Int };
        implement Source for Log { type Item = Int; fn read(&self) -> Int { self.last } }
    ";
    good(&format!("{declarations} fn get(x: &Log) -> &dyn Source<Item = Int> {{ x }}"));
    bad(&format!("{declarations} fn get(x: &Log) -> &dyn Source<Item = Bool> {{ x }}"));
    bad(&format!("{declarations} fn get(x: &Log) -> &dyn Source<Missing = Int> {{ x }}"));
}

#[test]
fn dyn_result_projections_require_declared_concrete_bindings() {
    let source = "
        type Packet<T> is Empty | Value(T);
        type Source is protocol { type Item; fn read(&self) -> Packet<Self.Item>; };
        type IntSource is ();
        implement Source for IntSource {
            type Item = Int; fn read(&self) -> Packet<Int> { Packet.Value(41) }
        }";
    good(&format!("{source} fn erase(x: &IntSource) -> &dyn Source<Item = Int> {{ x }}
        fn read(x: &dyn Source<Item = Int>) -> Packet<Int> {{ x.read() }}
        fn erase_generic<S: Source<Item = Int>>(x: &S) -> &dyn Source<Item = Int> {{ x }}"));
    for declaration in [
        "type Unbound is (&dyn Source);",
        "type WrongSlot is (&dyn Source<Other = Int>);",
        "type DuplicateSlot is (&dyn Source<Item = Int, Item = Bool>);",
        "type Defaults is protocol { type Item = Int; fn get(&self) -> Self.Item; };
         type UnboundDefault is (&dyn Defaults);",
        "fn erase(x: &IntSource) -> &dyn Source<Item = Bool> { x }",
        "fn erase_generic<S: Source>(x: &S) -> &dyn Source<Item = Int> { x }",
        "type Other is protocol { type Item; fn other(&self) -> Self.Item; };
         type Ambiguous is (&dyn Source<Item = Int> + Other);",
        "fn wrong(x: &dyn Source<Item = Int>) -> Packet<Bool> { x.read() }",
    ] {
        bad(&format!("{source} {declaration}"));
    }
    for output in ["Self", "Packet<Self>", "(Self.Item, Self)"] {
        unsafe_dyn(&format!("type Packet<T> is Empty | Value(T);
            type Source is protocol {{ type Item; fn read(&self) -> {output}; }};
            type Invalid is (&dyn Source<Item = Int>);"));
    }
}

#[test]
fn recursive_object_obligations_keep_independent_associated_bindings() {
    for (bound, expected) in [
        ("&dyn Feed<Item = Int>", true),
        ("&dyn Feed<Other = Int>", false),
        ("&dyn Feed", false),
    ] {
        let source = format!("type Feed is protocol {{
            type Item; fn next(&self) -> &dyn Feed<Item = Int>;
            fn another(&self) -> {bound}; fn get(&self) -> Self.Item;
        }};");
        assert_eq!(errors(&source).is_empty(), expected, "{source}");
    }
}

#[test]
fn associated_object_results_survive_source_and_metadata_replay() {
    for (provider, application, argument) in [
        ("public type Feed is protocol {type Item; fn get(&self)->Self.Item;};", "<Item=Int>", ""),
        ("public type Feed<T,N:meta Int> is protocol {type Item; fn get(&self, key:T)->Self.Item;};",
            "<Bool,7,Item=Int>", "true"),
    ] {
        for (result, valid) in [("Int", true), ("Bool", false)] {
            let consumer = format!("mount fixture.lib.Feed as Renamed;
                fn read(x:&dyn Renamed{application})->{result} {{x.get({argument})}}");
            let mut checker = replay(provider);
            checker.set_current_module_path("fixture.client");
            let metadata_consumer = format!("mount owner.Feed;
                fn read(x:&dyn Feed{application})->{result} {{x.get({argument})}}");
            let archive_ast = FastParser::new().parse_module_str(&metadata_consumer, FileId::new(19)).unwrap();
            let mut diagnostics = checker.prepare_module_declarations(&archive_ast);
            for item in &archive_ast.items {
                if let Err(error) = checker.check_item(item) { diagnostics.push(error); }
            }
            diagnostics.extend(checker.take_deferred_errors());
            assert_eq!(diagnostics.is_empty(), valid, "{metadata_consumer}: {diagnostics:?}");
            let errors = imported(&consumer, provider, None);
            assert_eq!(errors.is_empty(), valid, "{consumer}: {errors:?}");
        }
    }
}

#[test]
fn selected_generic_implementer_supplies_its_associated_default() {
    for assignment in ["", "type Item = Int;"] {
        let source = format!("type Marker is protocol {{}};
            type Reading is protocol {{ type Item = Int; fn read(&self) -> Self.Item; }};
            type Sensor<T> is {{ inner: T }};
            implement<T: Marker> Reading for Sensor<T> {{ {assignment} fn read(&self) -> Int {{ 21 }} }}
            fn require<R: Reading<Item = Int>>(source: R) {{}}
            fn forward<T: Marker>(source: Sensor<T>) {{ require(source); }}");
        good(&source);
    }
}

#[test]
fn associated_default_cannot_prove_a_missing_or_conflicting_implementation() {
    let prelude = "type Marker is protocol {};
        type Reading is protocol { type Item = Int; fn read(&self) -> Self.Item; };
        type Sensor<T> is { inner: T };
        fn require<R: Reading<Item = Int>>(source: R) {}";
    for implementation in ["", "implement<T: Marker> Reading for Sensor<T> {
        type Item = Bool; fn read(&self) -> Bool { true } }"] {
        bad(&format!("{prelude} {implementation}
            fn forward<T: Marker>(source: Sensor<T>) {{ require(source); }}"));
    }
    bad(&format!("{prelude}
        implement<T: Marker> Reading for Sensor<T> {{ fn read(&self) -> Int {{ 21 }} }}
        fn unbounded<T>(source: Sensor<T>) {{ require(source); }}"));
}

#[test]
fn writable_nominal_storage_cannot_erase_its_fixed_payload() {
    let declarations = "type Tag is protocol {};
        type Small is { value: Int };
        type Large is { first: Int, second: Int };
        implement Tag for Small {}
        implement Tag for Large {}
        type Carrier<T> is { value: T };";
    for tier in ["", "checked ", "unsafe "] {
        bad(&format!("{declarations}
            fn overwrite(slot: &{tier}mut Carrier<dyn Tag>) {{
                slot.value = Large {{ first: 1, second: 2 }};
            }}
            fn erase(slot: &{tier}mut Carrier<Small>) {{ overwrite(slot); }}"));
        good(&format!("{declarations}
            fn overwrite(slot: &{tier}mut Carrier<Small>) {{
                slot.value = Small {{ value: 2 }};
            }}
            fn keep(slot: &{tier}mut Carrier<Small>) {{ overwrite(slot); }}"));
    }
}

#[test]
fn writable_erased_receivers_keep_their_implementations_storage() {
    let declarations = "type Counter is protocol {
            fn set(&mut self, value: Int); fn get(&self) -> Int;
        };
        type Small is { value: Int };
        implement Counter for Small {
            fn set(&mut self, value: Int) { self.value = value; }
            fn get(&self) -> Int { self.value }
        }";
    good(&format!("{declarations}
        fn edit(counter: &mut dyn Counter) -> Int {{ counter.set(41); counter.get() }}
        fn use_erased(counter: &mut Small) -> Int {{ edit(counter) }}"));
}

#[test]
fn writable_wrapper_erasure_is_refused_without_any_write_in_the_callee() {
    let declarations = "type Tag is protocol {};
        type Small is { value: Int }; implement Tag for Small {}
        type Carrier<T> is { value: T };
        type Alias<T> is Carrier<T>;
        fn consume(slot: &mut Carrier<dyn Tag>) {}";
    for body in [
        "fn erase(slot: &mut Carrier<Small>) { consume(slot); }",
        "fn erase(slot: &mut Alias<Small>) { consume(slot); }",
        "fn erase(slot: &mut Carrier<Small>) -> &mut Carrier<dyn Tag> { slot as &mut Carrier<dyn Tag> }",
        "fn erase(slot: &mut Carrier<Small>) { let call: fn(&mut Carrier<Small>) = consume; call(slot); }",
    ] {
        bad(&format!("{declarations} {body}"));
    }
    good(&format!("{declarations} fn keep(slot: &mut Carrier<dyn Tag>) {{ consume(slot); }}"));
}


#[test]
fn generic_method_calls_retain_the_erased_receivers_declared_bounds() {
    let declarations = "type Counter is protocol {
        fn set(&mut self, value: Int); fn get(&self) -> Int;
    }; type Marker is protocol {};";
    for tier in ["", "checked ", "unsafe "] {
        good(&format!(
            "{declarations}
            fn edit<T: Counter>(value: &{tier}mut T) -> Int {{ value.set(73); value.get() }}
            fn probe(value: &{tier}mut dyn Counter) -> Int {{ edit(value) }}"
        ));
    }
    good(&format!(
        "{declarations}
        fn read<T: Counter + Marker>(value: &T) -> Int {{ value.get() }}
        fn probe(value: &dyn Counter + Marker) -> Int {{ read(value) }}"
    ));
    bad(&format!(
        "{declarations}
        fn read<T: Counter + Marker>(value: &T) -> Int {{ value.get() }}
        fn probe(value: &dyn Counter) -> Int {{ read(value) }}"
    ));
    bad(&format!(
        "{declarations}
        fn read<T: Counter + !Marker>(value: &T) -> Int {{ value.get() }}
        fn probe(value: &dyn Counter) -> Int {{ read(value) }}"
    ));
}

#[test]
fn generic_object_bounds_require_the_exact_associated_equality() {
    let declarations = "type Source is protocol { type Item; fn read(&self) -> Self.Item; };
        fn read<T: Source<Item = Int>>(value: &T) -> Int { value.read() }";
    good(&format!(
        "{declarations}
        fn probe(value: &dyn Source<Item = Int>) -> Int {{ read(value) }}"
    ));
    good(
        "type Source is protocol { type Item; fn read(&self) -> Self.Item; };
        fn read<Item, R: Source<Item = Item>>(value: &R) -> Item { value.read() }
        fn probe(value: &dyn Source<Item = Int>) -> Int { let result = read(value); result }",
    );
    for binding in ["Item = Bool", "Other = Int", ""] {
        let object = if binding.is_empty() {
            "dyn Source".to_owned()
        } else {
            format!("dyn Source<{binding}>")
        };
        bad(&format!(
            "{declarations} fn probe(value: &{object}) -> Int {{ read(value) }}"
        ));
    }
}

#[test]
fn inherited_object_evidence_preserves_protocol_arguments() {
    let declarations = "type Parent<T> is protocol { fn read(&self) -> T; };
        type Child is protocol extends Parent<Int> {};";
    good(&format!(
        "{declarations}
        fn read<T: Parent<Int>>(value: &T) -> Int {{ value.read() }}
        fn probe(value: &dyn Child) -> Int {{ read(value) }}"
    ));
    bad(&format!(
        "{declarations}
        fn read<T: Parent<Bool>>(value: &T) -> Bool {{ value.read() }}
        fn probe(value: &dyn Child) -> Bool {{ read(value) }}"
    ));
}

#[test]
fn inherited_object_unsafe_methods_cannot_supply_generic_evidence() {
    for method in [
        "fn create() -> Int;",
        "fn copy(&self) -> Self;",
        "fn map<T>(&self, value: T) -> T;",
    ] {
        bad(&format!(
            "type Parent is protocol {{ {method} }};
            type Child is protocol extends Parent {{}};
            fn inspect<T: Parent>(value: &T) {{}}
            fn probe(value: &dyn Child) {{ inspect(value); }}"
        ));
    }
}

#[test]
fn imported_object_evidence_keeps_the_declaring_protocol_identity() {
    let provider = "public type Source is protocol { type Item; fn read(&self) -> Self.Item; };
        public fn read<T: Source<Item = Int>>(value: &T) -> Int { value.read() }";
    let source = "mount fixture.lib.{Source as Chosen, read};
        fn probe(value: &dyn Chosen<Item = Int>) -> Int { read(value) }";
    let e = imported(source, provider, None);
    assert!(e.is_empty(), "{e:#?}");
    let foreign = "public type Source is protocol { type Item; fn read(&self) -> Self.Item; };";
    for source in [
        "mount fixture.lib.read; mount fixture.foreign.Source;
            fn probe(value: &dyn Source<Item = Int>) -> Int { read(value) }",
        "mount fixture.lib.{Source,read};
            fn probe(value: &dyn Source<Item = Bool>) -> Int { read(value) }",
    ] {
        assert!(
            !imported(source, provider, Some(foreign)).is_empty(),
            "{source}"
        );
    }
}

#[test]
fn unknown_dynamic_owner_cannot_supply_a_protocol_bound() {
    use verum_types::{Type, protocol::ProtocolBound};
    let checker = replay("type Source is protocol { fn read(&self) -> Int; };");
    let registry = checker.protocol_checker.read();
    let bound = ProtocolBound::simple(verum_ast::Path::new(
        [
            verum_ast::ty::PathSegment::Name(verum_ast::Ident::new("owner", Default::default())),
            verum_ast::ty::PathSegment::Name(verum_ast::Ident::new("Source", Default::default())),
        ]
        .into_iter()
        .collect(),
        Default::default(),
    ));
    for owner in ["owner.Source", "foreign.Source", "Missing"] {
        let object = Type::DynProtocol {
            bounds: [ProtocolBound::object(owner)].into_iter().collect(),
        };
        assert_eq!(
            registry
                .check_universal_bounds(&object, std::slice::from_ref(&bound), &[])
                .is_ok(),
            owner == "owner.Source",
            "{owner}"
        );
        assert_eq!(
            registry
                .check_bounds(&object, std::slice::from_ref(&bound))
                .is_ok(),
            owner == "owner.Source",
            "{owner}"
        );
    }
}


#[test]
fn unverified_dynamic_telescope_cannot_reuse_prior_evidence() {
    use verum_types::{
        Type,
        protocol::{ProtocolBound, ProtocolConstraints},
    };
    let checker = replay("type Source is protocol { fn read(&self) -> Int; };");
    let bound = ProtocolBound::simple(verum_ast::Path::single(verum_ast::Ident::new(
        "owner.Source",
        Default::default(),
    )));
    let object = Type::DynProtocol {
        bounds: [ProtocolBound::object("owner.Source")].into_iter().collect(),
    };
    let valid = checker
        .protocol_checker
        .read()
        .get_protocol_definition("owner.Source")
        .unwrap()
        .clone();
    assert!(
        checker
            .protocol_checker
            .read()
            .check_universal_bounds(&object, std::slice::from_ref(&bound), &[])
            .is_ok()
    );
    for constraints in [
        ProtocolConstraints::Unknown,
        ProtocolConstraints::Unsupported("missing declaration".into()),
    ] {
        let mut unverified = valid.clone();
        unverified.constraints = constraints;
        checker
            .protocol_checker
            .write()
            .register_protocol(unverified)
            .unwrap();
        assert!(
            checker
                .protocol_checker
                .read()
                .check_universal_bounds(&object, std::slice::from_ref(&bound), &[])
                .is_err()
        );
    }
}

#[test]
fn inherited_dynamic_evidence_preserves_mixed_type_and_value_binders() {
    let declarations = "type Parent<A, N:meta Int> is protocol { fn read(&self) -> A; };
        type Middle<A, N:meta Int> is protocol extends Parent<A,N> {};
        type Child is protocol extends Middle<Int,7> {};";
    for (parent, result, valid) in [
        ("Parent<Int,7>", "Int", true),
        ("Parent<Int,8>", "Int", false),
        ("Parent<Bool,7>", "Bool", false),
    ] {
        let source = format!("{declarations}
            fn read<T: {parent}>(value: &T) -> {result} {{value.read()}}
            fn probe(value: &dyn Child) -> {result} {{read(value)}}");
        let diagnostics = errors(&source);
        assert_eq!(diagnostics.is_empty(), valid, "{source}: {diagnostics:?}");
    }
}

#[test]
fn dynamic_inheritance_cannot_erase_an_unproved_refined_value_domain() {
    let source = "type Parent<N:meta Int{>=0}> is protocol {};
        type Child is protocol extends Parent<7> {};
        fn need<T:Parent<7>>(value:&T) {}
        fn probe(value:&dyn Child) {need(value)}";
    let diagnostics = errors(source);
    assert!(diagnostics.iter().any(|error|
        error.contains("refined protocol values require a checked refinement witness")),
        "{diagnostics:?}");
}

#[test]
fn generic_dynamic_arguments_control_dispatch_erasure_and_generic_calls() {
    let declarations = "
        type Policy<T> is protocol {fn read(&self)->T; fn put(&self, x:T);};
        type Marker is protocol {};
        type Log is ();
        implement Policy<Int> for Log {fn read(&self)->Int {41} fn put(&self, x:Int) {}}
        fn need<S:Policy<Int>>(value:&S)->Int { value.read() }";
    for body in [
        "fn inspect(value:&dyn Policy<Int>)->Int {value.put(41); value.read()}",
        "fn erase(value:&Log)->&dyn Policy<Int> {value}",
        "fn inspect<T>(value:&dyn Policy<T>, x:T)->T {value.put(x); value.read()}",
        "fn inspect(value:&dyn Marker + Policy<Int>)->Int {need(value)}",
    ] { good(&format!("{declarations} {body}")); }
    for body in [
        "fn inspect(value:&dyn Policy<Int>)->Bool {value.read()}",
        "fn inspect(value:&dyn Policy<Int>) {value.put(true);}",
        "fn inspect(value:&dyn Policy<Bool>)->Int {need(value)}",
        "fn erase(value:&Log)->&dyn Policy<Bool> {value}",
        "fn swap(x:&dyn Policy<Bool>)->&dyn Policy<Int> {x}",
        "fn missing(value:&dyn Policy) {}",
        "fn extra(value:&dyn Policy<Int,Bool>) {}",
        "fn wrong_kind(value:&dyn Policy<7>) {}",
        "fn unknown(value:&dyn Policy<Missing>) {}",
    ] { bad(&format!("{declarations} {body}")); }
}

#[test]
fn dynamic_application_defaults_kinds_constraints_and_inheritance() {
    let declarations = "
        type Flag is protocol {}; type Yes is (); implement Flag for Yes {}
        type Gate<T:Flag> is protocol {fn accept(&self, x:T);};
        type Family<T,N:meta Int> is protocol {fn read(&self)->T;};
        type Child<A> is protocol extends Family<A,7> {};
        type Copied<A,B=A> is protocol {fn value(&self)->B;};
        type Identity<A=Self> is protocol {};";
    for body in [
        "fn inherit(x:&dyn Child<Bool>)->Bool {x.read()}",
        "fn read<A:Flag>(x:&dyn Gate<A>, a:A) {x.accept(a);}",
        "fn concrete(x:&dyn Gate<Yes>) {}",
        "fn defaulted(x:&dyn Copied<Int>)->Int {x.value()}",
        "fn need<P:Family<Int,7>>(x:&P) {} fn check(x:&dyn Family<Int,7>) {need(x);}",
        "fn explicit(x:&dyn Identity<Int>) {}",
    ] { good(&format!("{declarations} {body}")); }
    for body in [
        "fn inherit(x:&dyn Child<Bool>)->Int {x.read()}",
        "fn wrong(x:&dyn Gate<Bool>) {}",
        "fn unproved<T>(x:&dyn Gate<T>) {}",
        "fn wrong(x:&dyn Family<Int,Bool>) {}",
        "fn need<P:Family<Int,8>>(x:&P) {} fn check(x:&dyn Family<Int,7>) {need(x);}",
        "fn erased_self(x:&dyn Identity) {}",
    ] { bad(&format!("{declarations} {body}")); }
}

#[test]
fn failed_parent_cannot_replace_the_childs_parameter_domain() {
    let source = "type Flag is protocol {}; type Gate<T:Flag> is protocol {};
        type Broken<T:Flag> is protocol {fn get(&self)->Self.Missing;};
        type Child<T:Flag> is protocol extends Broken<T> {fn edit(&self, x:&dyn Gate<T>);};";
    let diagnostics = errors(source);
    assert!(diagnostics.iter().any(|error| error.contains("Missing")), "{diagnostics:?}");
    assert!(!diagnostics.iter().any(|error| error.contains("no implementation proves")), "{diagnostics:?}");
}

#[test]
fn imported_dynamic_arguments_keep_owner_and_associated_equality() {
    let provider = "public type Policy<T> is protocol {type Item; fn read(&self, t:T)->Self.Item;};";
    let source = "mount fixture.lib.Policy as Chosen;
        fn client(x:&dyn Chosen<Int,Item=Bool>)->Bool {x.read(2)}";
    let diagnostics = imported(source, provider, None);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    for source in [
        "mount fixture.lib.Policy as Chosen;
            fn client(x:&dyn Chosen<Int,Item=Bool>)->Bool {x.read(false)}",
        "mount fixture.lib.Policy;
            fn client(x:&dyn Policy<Int,Item=Bool>)->Int {x.read(2)}",
        "mount fixture.lib.Policy; mount fixture.foreign.Policy as Other;
            fn client(x:&dyn Policy<Int,Item=Bool>)->&dyn Other<Int,Item=Bool> {x}",
        "mount fixture.lib.Policy; fn client(x:&dyn Policy<Int,Other=Bool>) {}",
    ] {
        assert!(!imported(source, provider, Some(provider)).is_empty(), "{source}");
    }
}

#[test]
fn record_constructs_with_the_selected_dynamic_type_arguments() {
    let declarations = r#"
        type Knows<T> is protocol { type Reply; fn observe(&self, stamp: T) -> Self.Reply; };
        type Classified<T, R> is { stamp: T, reader: dyn Knows<T, Reply=R> };
    "#;
    for (argument, reply, accepted) in [
        ("X", "Y", true),
        ("Y", "X", false),
        ("X", "X", false),
        ("Y", "Y", false),
    ] {
        let source = format!("{declarations}
            fn classified<X, Y>(stamp: X, reader: dyn Knows<{argument}, Reply={reply}>) -> Classified<X, Y> {{
                Classified {{ stamp, reader }}
            }}");
        let diagnostics = errors(&source);
        assert_eq!(diagnostics.is_empty(), accepted, "{source}\n{diagnostics:?}");
    }
}

#[test]
fn an_imported_record_retains_its_dynamic_protocol_owner() {
    let provider = r#"
        public type Knows<T> is protocol { fn accepts(&self, stamp: T) -> Bool; };
        public type Classified<T> is { public stamp: T, public reader: dyn Knows<T> };
    "#;
    let other = "public type Knows<T> is protocol { fn accepts(&self, stamp: T) -> Bool; };";
    for (selected, accepted) in [("fixture.lib", true), ("fixture.foreign", false)] {
        let consumer = format!(r#"
            mount fixture.lib.Classified;
            mount {selected}.Knows;
            fn classified<X>(stamp: X, reader: dyn Knows<X>) -> Classified<X> {{
                Classified {{ stamp, reader }}
            }}
        "#);
        let diagnostics = imported(&consumer, provider, Some(other));
        assert_eq!(diagnostics.is_empty(), accepted, "{consumer}\n{diagnostics:?}");
    }
}
