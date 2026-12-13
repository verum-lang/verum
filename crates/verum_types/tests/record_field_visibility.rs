//! T1713: imported nominal records retain their declared field visibility.
//! Source imports and descriptor consumers are independent paths here; the
//! compiler bootstrap companion exercises actual archive production separately.
use std::sync::Arc;
use verum_ast::{FileId, ItemKind, Visibility};
use verum_common::{List, ResourceDiscipline, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::TypeChecker;
use verum_types::core_metadata::{
    CoreMetadata, FieldDescriptor, TypeDescriptor, TypeDescriptorKind,
};

const ALPHA: &str = r#"
    public type Packet is { body: Int, public alpha_only: Int };
    implement Packet {
        public fn new(body: Int) -> Packet { Packet { body, alpha_only: 3 } }
    }
"#;
const BETA: &str = r#"
    public type Packet is { public body: Bool, public beta_only: Int };
    implement Packet {
        public fn new(body: Bool) -> Packet { Packet { body, beta_only: 5 } }
    }
"#;
const OWNERS: [&str; 2] = ["core.field_alpha", "core.field_beta"];
const DECLARED_DEREF: &str = r#"
    type Deref is protocol { type Target; fn deref(&self) -> &Self.Target; };
    type Carrier<Noise, Item> is { noise: Noise, payload: Item };
    implement<Noise, Item> Deref for Carrier<Noise, Item> {
        type Target = Item;
        fn deref(&self) -> &Item { &self.payload }
    }
"#;

#[derive(Clone, Copy, Debug)]
enum Input {
    Source,
    Metadata { eager: bool },
}

fn metadata(reverse: bool) -> CoreMetadata {
    let mut metadata = CoreMetadata::default();
    let mut declarations = [
        (OWNERS[0], "Int", "alpha_only"),
        (OWNERS[1], "Bool", "beta_only"),
    ];
    if reverse {
        declarations.reverse();
    }
    for (owner, body, own_field) in declarations {
        let descriptor = TypeDescriptor {
            source_declaration: None,
            name: "Packet".into(),
            module_path: owner.into(),
            origin_module_path: None,
            generic_params: List::new(),
            kind: TypeDescriptorKind::Record {
                fields: [("body", body), (own_field, "Int")]
                    .into_iter()
                    .map(|(name, ty)| FieldDescriptor {
                        name: name.into(),
                        ty: ty.into(),
                        is_public: owner != OWNERS[0] || name != "body",
                        declared_visibility: Some(if owner == OWNERS[0] && name == "body" {
                            Visibility::Private
                        } else {
                            Visibility::Public
                        }),
                    })
                    .collect(),
            },
            size: Some(16),
            alignment: Some(8),
            methods: List::new(),
            implements: List::new(),
            decl_span: None,
            is_public: true,
            is_transparent_wrapper: false,
            resource_discipline: ResourceDiscipline::Unrestricted,
        };
        let exact: Text = format!("{owner}.Packet").into();
        metadata.types.insert(exact.clone(), descriptor.clone());
        metadata.type_declaration_order.push(exact);
        // Deliberately vary the flat-slot winner while retaining both owners.
        metadata.types.insert("Packet".into(), descriptor);
    }
    metadata
}

fn check(consumer: &str, input: Input, reverse: bool, local: bool) -> (TypeChecker, List<Text>) {
    check_in_module("consumer", consumer, input, reverse, local)
}

fn check_in_module(owner: &str, consumer: &str, input: Input, reverse: bool, local: bool) -> (TypeChecker, List<Text>) {
    check_with_facades(owner, consumer, input, reverse, local, &[])
}

fn check_with_facades(
    owner: &str, consumer: &str, input: Input, reverse: bool, local: bool,
    facades: &[(&str, &str)],
) -> (TypeChecker, List<Text>) {
    let mut checker = match input {
        Input::Source => TypeChecker::new(),
        Input::Metadata { eager } => {
            let metadata = Arc::new(metadata(reverse));
            if eager {
                TypeChecker::new_with_core_eager(metadata)
            } else {
                TypeChecker::new_with_core(metadata)
            }
        }
    };
    checker.register_primitives();
    checker.set_current_module_path(owner);
    let mut registry = ModuleRegistry::new();
    let mut declarations = List::from_iter([(OWNERS[0], ALPHA), (OWNERS[1], BETA)]);
    declarations.extend(facades.iter().copied());
    let consumer_id = declarations.len() as u32;
    if reverse {
        declarations.reverse();
    }
    for (index, (owner, source)) in declarations.into_iter().enumerate() {
        let source = if matches!(input, Input::Source) && !local {
            source
        } else {
            ""
        };
        let id = ModuleId::new(index as u32);
        let file = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file)
            .expect("source grammar");
        let path = ModulePath::from_str(owner);
        let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file, source.into());
        info.exports = extract_exports_from_module(&ast, id, &path).expect("source exports");
        registry.register(info);
    }
    let ast = FastParser::new()
        .parse_module_str(consumer, FileId::new(consumer_id))
        .expect("consumer grammar");
    let id = ModuleId::new(consumer_id);
    let path = ModulePath::from_str(owner);
    let mut info = ModuleInfo::new(
        id,
        path.clone(),
        ast.clone(),
        FileId::new(consumer_id),
        consumer.into(),
    );
    info.exports = extract_exports_from_module(&ast, id, &path).expect("consumer exports");
    registry.register(info);
    checker.set_module_registry_direct(registry.clone());
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Mount(import) = &item.kind {
            if let Err(error) = checker.process_import(import, owner, &registry) {
                errors.push(format!("{error:?}").into());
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
            errors.push(format!("{error:?}").into());
        }
    }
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
            .diagnostic_sources()
            .iter()
            .map(|error| Text::from(format!("{error:?}"))),
    );
    errors.extend(checker.diagnostics().iter().filter(|diagnostic| diagnostic.is_error())
        .map(|diagnostic| Text::from(diagnostic.message())));
    (checker, errors)
}

#[test]
fn relative_record_constructors_use_the_declaring_owner() {
    for input in [Input::Source, Input::Metadata { eager: false }, Input::Metadata { eager: true }] {
        for reverse in [false, true] {
            for (owner, prefix) in [("core.client", "super"), ("core.nested.client", "super.super")] {
                for annotation in [Text::new(), Text::from(format!(": {prefix}.field_beta.Packet"))] {
                    let source = format!("fn probe() -> Bool {{ let value{annotation} = {prefix}.field_beta.Packet {{ body: true, beta_only: 5 }}; value.body }}");
                    let (_, errors) = check_in_module(owner, &source, input, reverse, false);
                    assert!(errors.is_empty(), "{input:?}, {owner}, reverse={reverse}: {errors:?}");
                }
            }
        }
    }
}

#[test]
fn relative_record_constructors_preserve_private_fields() {
    for input in [Input::Source, Input::Metadata { eager: false }, Input::Metadata { eager: true }] {
        for reverse in [false, true] {
            let source = "fn probe() { let value = super.field_alpha.Packet { body: 1, alpha_only: 3 }; }";
            let (_, errors) = check_in_module("core.client", source, input, reverse, false);
            assert!(errors.iter().any(|error| error.contains("VisibilityError")
                && error.contains("body") && error.contains("private")
                && error.contains("core.field_alpha")), "{input:?}: {errors:?}");
        }
    }
}

#[test]
fn relative_record_constructors_do_not_borrow_a_sibling_layout() {
    for input in [Input::Source, Input::Metadata { eager: false }, Input::Metadata { eager: true }] {
        for reverse in [false, true] {
            let source = "fn probe() { let value = super.field_beta.Packet { body: 1, beta_only: 5 }; }";
            let (_, errors) = check_in_module("core.client", source, input, reverse, false);
            assert!(errors.iter().any(|error| error.contains("Type mismatch in field 'body'")
                && error.contains("Bool") && error.contains("Int")), "{input:?}: {errors:?}");
        }
    }
}

fn assert_private(input: Input, body: &str) {
    for reverse in [false, true] {
        let source = format!(
            "mount core.field_alpha.{{Packet as A}}; mount core.field_beta.{{Packet as B}}; {body}"
        );
        let (_, errors) = check(&source, input, reverse, false);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("VisibilityError") && e.contains("body")),
            "{input:?}, reverse={reverse}: private field must be specifically refused: {errors:?}"
        );
    }
}

#[test]
fn source_external_private_read_is_refused() {
    assert_private(Input::Source, "fn probe(value: &A) -> Int { value.body }");
}

#[test]
fn source_external_private_write_is_refused() {
    assert_private(Input::Source, "fn probe(value: &mut A) { value.body = 7; }");
}

#[test]
fn source_inferred_private_construction_is_refused() {
    assert_private(
        Input::Source,
        "fn probe() { let value = A { body: 7, alpha_only: 3 }; }",
    );
}

#[test]
fn source_annotated_private_construction_is_refused() {
    assert_private(
        Input::Source,
        "fn probe() { let value: A = A { body: 7, alpha_only: 3 }; }",
    );
}

#[test]
fn source_private_record_pattern_is_refused() {
    assert_private(
        Input::Source,
        "fn probe(value: A) -> Int { let A { body, .. } = value; body }",
    );
}

#[test]
fn source_private_spread_construction_is_refused() {
    assert_private(
        Input::Source,
        "fn probe(value: A) -> A { A { alpha_only: 7, ..value } }",
    );
}

#[test]
fn source_private_optional_field_is_refused() {
    assert_private(
        Input::Source,
        "fn probe(value: A) { let selected = value?.body; }",
    );
}

#[test]
fn source_alias_keeps_private_field_owner() {
    assert_private(
        Input::Source,
        "type Alias is A; fn probe(value: &Alias) -> Int { value.body }",
    );
}

#[test]
fn source_local_private_fields_remain_usable() {
    let source = format!(
        "{ALPHA} fn probe() -> Int {{ let mut value = Packet {{ body: 1, alpha_only: 3 }}; value.body = 7; value.body }}"
    );
    let (_, errors) = check(&source, Input::Source, false, true);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn source_public_fields_remain_usable() {
    let source = "mount core.field_alpha.{Packet as A}; mount core.field_beta.{Packet as B}; fn first(value: &A) -> Int { value.alpha_only } fn second(value: &mut B) -> Bool { value.body = true; value.body }";
    let (_, errors) = check(source, Input::Source, false, false);
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn metadata_external_private_read_is_refused() {
    for eager in [false, true] {
        assert_private(
            Input::Metadata { eager },
            "fn probe(value: &A) -> Int { value.body }",
        );
    }
}

#[test]
fn metadata_external_private_write_is_refused() {
    for eager in [false, true] {
        assert_private(
            Input::Metadata { eager },
            "fn probe(value: &mut A) { value.body = 7; }",
        );
    }
}

#[test]
fn metadata_external_private_construction_is_refused() {
    for eager in [false, true] {
        assert_private(
            Input::Metadata { eager },
            "fn probe() { let value: A = A { body: 7, alpha_only: 3 }; }",
        );
    }
}

#[test]
fn metadata_public_fields_remain_usable() {
    for eager in [false, true] {
        let source = "mount core.field_alpha.{Packet as A}; mount core.field_beta.{Packet as B}; fn first(value: &A) -> Int { value.alpha_only } fn second(value: &mut B) -> Bool { value.body = true; value.body }";
        let (_, errors) = check(source, Input::Metadata { eager }, false, false);
        assert!(errors.is_empty(), "{errors:?}");
    }
}

#[test]
fn source_compound_private_write_is_refused() {
    assert_private(
        Input::Source,
        "fn probe(value: &mut A) { value.body += 7; }",
    );
}

#[test]
fn source_private_scalar_field_call_remains_refused() {
    for reverse in [false, true] {
        let source = "mount core.field_alpha.{Packet as A}; mount core.field_beta.{Packet as B}; fn probe(value: A) -> Int { value.body() }";
        let (_, errors) = check(source, Input::Source, reverse, false);
        // This nominal receiver already refuses scalar-field call syntax.
        // Preserve that boundary without claiming it was an accepted bypass.
        assert!(
            errors.iter().any(
                |e| (e.contains("VisibilityError") || e.contains("MethodNotFound"))
                    && e.contains("body")
            ),
            "{errors:?}"
        );
    }
}

#[test]
fn source_inferred_factory_value_keeps_private_fields() {
    assert_private(
        Input::Source,
        "fn probe() -> Int { let value = A.new(7); value.body }",
    );
}

#[test]
fn source_generic_alias_keeps_private_owner() {
    for alias in ["Identity<A>", "Identity<Identity<A>>"] {
        assert_private(
            Input::Source,
            &format!("type Identity<T> is T; fn probe(value: &{alias}) -> Int {{ value.body }}"),
        );
    }
}

#[test]
fn metadata_generic_alias_keeps_private_owner() {
    for eager in [false, true] {
        for alias in ["Identity<A>", "Identity<Identity<A>>"] {
            assert_private(
                Input::Metadata { eager },
                &format!(
                    "type Identity<T> is T; fn probe(value: &{alias}) -> Int {{ value.body }}"
                ),
            );
        }
    }
}

#[test]
fn auto_dereference_keeps_private_owner() {
    for input in [
        Input::Source,
        Input::Metadata { eager: false },
        Input::Metadata { eager: true },
    ] {
        assert_private(input, &format!(
            "{DECLARED_DEREF} fn probe(value: &Carrier<Bool, A>) -> Int {{ value.body }}"
        ));
    }
}

#[test]
fn generic_aliases_and_auto_dereference_keep_public_fields() {
    for input in [
        Input::Source,
        Input::Metadata { eager: false },
        Input::Metadata { eager: true },
    ] {
        for reverse in [false, true] {
            for alias in ["Identity<B>", "Identity<Identity<B>>", "Carrier<Int, B>"] {
                let source = format!(
                    "mount core.field_alpha.{{Packet as A}}; mount core.field_beta.{{Packet as B}}; {DECLARED_DEREF} type Identity<T> is T; fn probe(value: &{alias}) -> Bool {{ value.body }}"
                );
                let (_, errors) = check(&source, input, reverse, false);
                assert!(
                    errors.is_empty(),
                    "{input:?}, reverse={reverse}, {alias}: {errors:?}"
                );
            }
        }
    }
}

#[test]
fn pointer_spellings_do_not_grant_undeclared_field_delegation() {
    for input in [Input::Source, Input::Metadata { eager: false }, Input::Metadata { eager: true }] {
        for name in ["Heap", "Shared", "Unique", "Rc", "Arc", "Envelope"] {
            let source = format!(
                "mount core.field_beta.{{Packet as B}};
                type {name}<T> is {{ payload: T }};
                fn probe(value: &{name}<B>) -> Bool {{ value.body }}"
            );
            let (_, errors) = check(&source, input, false, false);
            assert!(errors.iter().any(|error| error.contains("UnknownField")
                && error.contains(&format!("consumer.{name}"))
                && error.contains("field: Text { inner: \"body\" }")),
                "{input:?}, {name}: {errors:?}");
        }
    }
}

#[test]
fn metadata_private_record_pattern_is_refused() {
    for eager in [false, true] {
        assert_private(
            Input::Metadata { eager },
            "fn probe(value: A) -> Int { let A { body, .. } = value; body }",
        );
    }
}

#[test]
fn metadata_private_optional_field_is_refused() {
    for eager in [false, true] {
        assert_private(
            Input::Metadata { eager },
            "fn probe(value: A) { let selected = value?.body; }",
        );
    }
}

#[test]
fn public_record_construction_and_pattern_remain_usable() {
    for input in [
        Input::Source,
        Input::Metadata { eager: false },
        Input::Metadata { eager: true },
    ] {
        for reverse in [false, true] {
            let source = "mount core.field_beta.{Packet as B}; fn probe() -> Bool { let value: B = B { body: true, beta_only: 5 }; let B { body, .. } = value; body }";
            let (_, errors) = check(source, input, reverse, false);
            assert!(
                errors.is_empty(),
                "{input:?}, reverse={reverse}: {errors:?}"
            );
        }
    }
}

#[test]
fn a_structural_annotation_cannot_expose_private_record_fields() {
    for input in [
        Input::Source,
        Input::Metadata { eager: false },
        Input::Metadata { eager: true },
    ] {
        for probe in [
            "fn probe(value: A) -> Int { let fields: { body: Int, alpha_only: Int } = value; fields.body }",
            "fn unpack(value: { body: Int, alpha_only: Int }) -> Int { value.body } fn probe(value: A) -> Int { unpack(value) }",
        ] {
            let source = format!("mount core.field_alpha.{{Packet as A}}; {probe}");
            let (_, errors) = check(&source, input, false, false);
            assert!(
                !errors.is_empty(),
                "{input:?}: structural coercion cannot erase private authority: {probe}"
            );
        }
    }
}

#[test]
fn a_structural_annotation_preserves_public_record_fields() {
    for input in [
        Input::Source,
        Input::Metadata { eager: false },
        Input::Metadata { eager: true },
    ] {
        for probe in [
            "fn probe(value: B) -> Bool { let fields: { body: Bool, beta_only: Int } = value; fields.body }",
            "fn unpack(value: { body: Bool, beta_only: Int }) -> Bool { value.body } fn probe(value: B) -> Bool { unpack(value) }",
        ] {
            let source = format!("mount core.field_beta.{{Packet as B}}; {probe}");
            let (_, errors) = check(&source, input, false, false);
            assert!(
                errors.is_empty(),
                "{input:?}: public structural view: {errors:?}"
            );
        }
    }
}

#[test]
fn a_qualified_reexport_constructs_the_declaring_record() {
    let facades = [
        ("core.packets", "public mount core.field_beta.Packet;"),
        ("core.routed", "public mount core.packets.Packet as Envelope;"),
    ];
    for reverse in [false, true] {
        for path in ["core.packets.Packet", "core.routed.Envelope"] {
            let good = format!("fn read() -> Bool {{ let p = {path} {{ body: true, beta_only: 7 }}; p.body }}");
            let (_, errors) = check_with_facades("consumer", &good, Input::Source, reverse, false, &facades);
            assert!(errors.is_empty(), "{path}: {errors:?}");
            let wrong = format!("fn read() -> Bool {{ let p = {path} {{ body: 99, beta_only: 7 }}; p.body }}");
            let (_, errors) = check_with_facades("consumer", &wrong, Input::Source, reverse, false, &facades);
            assert!(!errors.is_empty(), "{path} accepted an Int for Bool");
        }
    }
}

#[test]
fn reexporting_a_record_preserves_private_fields_and_mounts() {
    let facades = [
        ("core.locked", "public mount core.field_alpha.Packet;"),
        ("core.hidden", "mount core.field_beta.Packet;"),
    ];
    let private = "fn wrong() -> core.field_alpha.Packet { core.locked.Packet { body: 1, alpha_only: 2 } }";
    for reverse in [false, true] {
        let (_, errors) = check_with_facades("consumer", private, Input::Source, reverse, false, &facades);
        assert!(errors.iter().any(|e| e.contains("body") && e.contains("private")), "{errors:?}");
        for bad in ["core.hidden.Packet", "core.locked.Unknown"] {
            let client = format!("fn wrong() -> Bool {{ let p = {bad} {{ body: true, beta_only: 2 }}; p.body }}");
            let (_, errors) = check_with_facades("consumer", &client, Input::Source, reverse, false, &facades);
            assert!(!errors.is_empty(), "{bad} became publicly constructible");
        }
    }
}

#[test]
fn field_suggestions_follow_the_visible_declaration_even_with_a_shared_leaf() {
    for input in [Input::Source, Input::Metadata { eager: false }, Input::Metadata { eager: true }] {
        for reverse in [false, true] {
            let (_, errors) = check(
                "mount core.field_alpha.Packet as Item; fn read(p: Item) -> Int { p.bod }",
                input, reverse, false,
            );
            let issue = errors.iter().find(|e| e.contains("UnknownField"))
                .unwrap_or_else(|| panic!("{input:?} {reverse}: {errors:?}"));
            assert!(issue.contains("alpha_only"), "{issue}");
            assert!(!issue.contains("beta_only") && !issue.contains("body"), "{issue}");
        }
    }
}
