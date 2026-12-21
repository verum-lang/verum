//! Qualified source lookup retains exact metadata authority in a mixed module.
//! Metadata is synthetic consumer input; this does not exercise archive production.

use std::sync::Arc; // The public TypeChecker metadata constructor takes Arc.
use verum_ast::{FileId, ItemKind, Visibility};
use verum_common::{List, ResourceDiscipline, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::{
    TypeChecker,
    core_metadata::{CoreMetadata, FieldDescriptor, TypeDescriptor, TypeDescriptorKind},
};

const OWNER: &str = "core.mixed.defining";
const KEY: &str = "core.mixed.defining.Packet";

fn metadata(declaring_owner: &str, indexed_key: &str) -> CoreMetadata {
    let descriptor = TypeDescriptor {
        source_declaration: None,
        name: "Packet".into(),
        module_path: "archive.bundle".into(),
        origin_module_path: Some(declaring_owner.into()),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Record {
            fields: List::from_iter([FieldDescriptor {
                name: "body".into(),
                ty: "Int".into(),
                is_public: true,
                declared_visibility: Some(Visibility::Public),
            }]),
        },
        size: Some(8),
        alignment: Some(8),
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    let mut metadata = CoreMetadata::default();
    metadata
        .types
        .insert(indexed_key.into(), descriptor.clone());
    metadata.types.insert("Packet".into(), descriptor);
    metadata.type_declaration_order.push(indexed_key.into());
    // Exercise the actual metadata reader without inventing a parsed Packet.
    serde_json::from_slice(&serde_json::to_vec(&metadata).unwrap()).unwrap()
}

fn check(
    owner_source: &str,
    caller: &str,
    consumer: &str,
    metadata: CoreMetadata,
    eager: bool,
) -> List<Text> {
    check_with_modules(owner_source, caller, consumer, metadata, eager, &[])
}

fn check_with_modules(
    owner_source: &str,
    caller: &str,
    consumer: &str,
    metadata: CoreMetadata,
    eager: bool,
    additional_modules: &[(&str, &str)],
) -> List<Text> {
    let metadata = Arc::new(metadata);
    let mut checker = if eager {
        TypeChecker::new_with_core_eager(metadata)
    } else {
        TypeChecker::new_with_core(metadata)
    };
    checker.register_primitives();
    checker.set_current_module_path(caller);
    let mut registry = ModuleRegistry::new();
    let mut consumer_ast = None;
    for (index, (owner, source)) in [(OWNER, owner_source)]
        .into_iter()
        .chain(additional_modules.iter().copied())
        .chain([(caller, consumer)])
        .enumerate()
    {
        if index == 0 && caller == OWNER {
            continue;
        }
        let file = FileId::new(index as u32);
        let ast = FastParser::new()
            .parse_module_str(source, file)
            .expect("fixture grammar");
        let path = ModulePath::from_str(owner);
        let id = ModuleId::new(index as u32);
        let mut module = ModuleInfo::new(id, path.clone(), ast.clone(), file, source.into());
        module.exports = extract_exports_from_module(&ast, id, &path).expect("fixture exports");
        registry.register(module);
        if owner == caller {
            consumer_ast = Some(ast);
        }
    }
    checker.set_module_registry_direct(registry);
    let ast = consumer_ast.expect("consumer module");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Function(function) = &item.kind {
            if let Err(error) = checker.register_function_signature(function) {
                errors.push(format!("{error:?}").into());
            }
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
    errors
}

fn probe() -> Text {
    format!("fn probe(value: &{KEY}) -> Int {{ value.body }}").into()
}

#[test]
fn same_owner_source_function_can_use_its_metadata_only_record() {
    for eager in [false, true] {
        let errors = check("", OWNER, probe().as_str(), metadata(OWNER, KEY), eager);
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
    }
}

#[test]
fn nonempty_provider_does_not_hide_its_exact_metadata_declaration() {
    for eager in [false, true] {
        let errors = check(
            "public fn unrelated() {}",
            "core.consumer",
            probe().as_str(),
            metadata(OWNER, KEY),
            eager,
        );
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
    }
}

#[test]
fn empty_provider_keeps_the_metadata_only_route() {
    for eager in [false, true] {
        let errors = check(
            "",
            "core.consumer",
            probe().as_str(),
            metadata(OWNER, KEY),
            eager,
        );
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
    }
}

#[test]
fn nonempty_source_module_still_refuses_a_missing_type() {
    for eager in [false, true] {
        let errors = check(
            "public fn unrelated() {}",
            "core.consumer",
            probe().as_str(),
            CoreMetadata::default(),
            eager,
        );
        assert!(
            errors
                .iter()
                .any(|error| error.contains("TypeNotFound") && error.contains(KEY)),
            "eager={eager}: {errors:?}"
        );
    }
}

#[test]
fn foreign_same_leaf_descriptor_cannot_supply_the_missing_owner() {
    for eager in [false, true] {
        for index in ["core.foreign.Packet", KEY] {
            let errors = check(
                "public fn unrelated() {}",
                "core.consumer",
                probe().as_str(),
                metadata("core.foreign", index),
                eager,
            );
            assert!(
                errors
                    .iter()
                    .any(|error| error.contains("TypeNotFound") && error.contains(KEY)),
                "eager={eager}, index={index}: {errors:?}"
            );
        }
    }
}

#[test]
fn private_source_declaration_is_not_replaced_by_public_metadata() {
    for eager in [false, true] {
        let errors = check(
            "type Packet is { public body: Int };",
            "core.consumer",
            probe().as_str(),
            metadata(OWNER, KEY),
            eager,
        );
        assert!(
            errors.iter().any(|error| error.contains("VisibilityError")
                && error.contains("name: Text { inner: \"Packet\" }")
                && error.contains(OWNER)),
            "eager={eager}: {errors:?}"
        );
    }
}


fn assert_source_route_refused(owner_source: &str, modules: &[(&str, &str)]) {
    for eager in [false, true] {
        let errors = check_with_modules(
            owner_source, "core.consumer", probe().as_str(),
            metadata(OWNER, KEY), eager, modules,
        );
        assert!(
            errors.iter().any(|error| error.contains("TypeNotFound") && error.contains(KEY)),
            "eager={eager}, source={owner_source}: {errors:?}",
        );
    }
}

#[test]
fn missing_explicit_source_reexports_do_not_borrow_local_metadata() {
    for source in [
        "public mount core.absent.Packet;",
        "public mount core.absent.{Packet};",
        "public mount core.absent.{Target as Packet};",
    ] {
        assert_source_route_refused(source, &[]);
    }
}

#[test]
fn private_target_reexport_does_not_borrow_local_metadata() {
    assert_source_route_refused(
        "public mount core.hidden.{Packet};",
        &[("core.hidden", "type Packet is { public body: Int };")],
    );
}

#[test]
fn private_mount_does_not_export_a_metadata_homonym() {
    assert_source_route_refused(
        "mount core.hidden.{Packet};",
        &[("core.hidden", "public type Packet is { public body: Int };")],
    );
}

#[test]
fn cyclic_source_reexport_does_not_borrow_local_metadata() {
    assert_source_route_refused(
        "public mount core.looping.{Packet};",
        &[("core.looping", "public mount core.mixed.defining.{Packet};")],
    );
}

#[test]
fn public_source_reexports_keep_the_declared_target_before_metadata() {
    for eager in [false, true] {
        for (owner_source, target_source) in [
            ("public mount core.target.{Packet};", "public type Packet is { public body: Bool };"),
            ("public mount core.target.{Target as Packet};", "public type Target is { public body: Bool };"),
        ] {
            let consumer = format!("fn probe(value: &{KEY}) -> Bool {{ value.body }}");
            let errors = check_with_modules(
                owner_source, "core.consumer", &consumer,
                metadata(OWNER, KEY), eager, &[("core.target", target_source)],
            );
            // The conflicting local metadata says Int. A clean Bool result
            // therefore proves the re-export selected its source declaration.
            assert!(errors.is_empty(), "eager={eager}, source={owner_source}: {errors:?}");
        }
    }
}

#[test]
fn renamed_mount_does_not_claim_its_original_spelling() {
    for eager in [false, true] {
        let errors = check(
            "public mount core.absent.{Packet as Other};",
            "core.consumer", probe().as_str(), metadata(OWNER, KEY), eager,
        );
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
    }
}

#[test]
fn source_variant_payload_can_mount_an_archived_type_by_its_declaring_owner() {
    let consumer = "fn inspect(e: app.outer.Failure) -> Int { match e { app.outer.Failure.Absent => 1, app.outer.Failure.Bad(_) => 2 } }";
    let outer =
        "mount core.mixed.defining.{Packet as Cause}; public type Failure is Absent | Bad(Cause);";
    for eager in [false, true] {
        let errors = check_with_modules(
            "",
            "app.main",
            consumer,
            metadata(OWNER, KEY),
            eager,
            &[("app.outer", outer)],
        );
        assert!(errors.is_empty(), "eager={eager}: {errors:?}");
        let errors = check_with_modules(
            "",
            "app.main",
            consumer,
            metadata("foreign.owner", KEY),
            eager,
            &[("app.outer", outer)],
        );
        assert!(
            !errors.is_empty(),
            "foreign descriptor accepted, eager={eager}"
        );
        let mut private = metadata(OWNER, KEY);
        for descriptor in private.types.values_mut() {
            descriptor.is_public = false;
        }
        let errors = check_with_modules(
            "",
            "app.main",
            consumer,
            private,
            eager,
            &[("app.outer", outer)],
        );
        assert!(
            !errors.is_empty(),
            "private descriptor accepted, eager={eager}"
        );
    }
}

#[test]
fn archived_glob_types_in_source_signatures_require_a_public_unambiguous_export() {
    let consumer = "fn inspect(e: app.outer.Failure) -> Int { match e { app.outer.Failure.Absent => 1, app.outer.Failure.Bad(_) => 2 } }";
    let mut archive = metadata(OWNER, KEY);
    let mut other = archive.types.get(&Text::from(KEY)).unwrap().clone();
    other.origin_module_path = Some("core.other".into());
    archive.types.insert("core.other.Packet".into(), other);
    let mut private = archive.types.get(&Text::from(KEY)).unwrap().clone();
    private.is_public = false;
    private.origin_module_path = Some("core.hidden".into());
    archive.types.insert("core.hidden.Packet".into(), private);
    for (surface, owner) in [
        ("core.prelude", OWNER),
        ("core.same", OWNER),
        ("core.other_surface", "core.other"),
        ("core.private_surface", "core.hidden"),
    ] {
        archive.module_reexports.insert(
            surface.into(),
            List::from_iter([("Cause".into(), "Packet".into(), owner.into())]),
        );
    }
    for eager in [false, true] {
        for (mounts, accepts) in [
            ("mount core.prelude.*;", true),
            ("mount core.{prelude.*};", true),
            ("mount core.prelude.*; mount core.same.*;", true),
            ("mount core.unrelated.*;", false),
            ("mount core.private_surface.*;", false),
            ("mount core.prelude.*; mount core.absent.{Cause};", false),
            ("mount core.prelude.*; mount core.other_surface.*;", false),
            ("mount core.other_surface.*; mount core.prelude.*;", false),
        ] {
            let outer = format!("{mounts} public type Failure is Absent | Bad(Cause);");
            let errors = check_with_modules(
                "",
                "app.main",
                consumer,
                archive.clone(),
                eager,
                &[("app.outer", &outer)],
            );
            if accepts {
                assert!(errors.is_empty(), "eager={eager}, {mounts}: {errors:?}");
            } else {
                assert!(
                    errors.iter().any(|e| e.contains("TypeNotFound")),
                    "eager={eager}, {mounts}: {errors:?}"
                );
            }
        }
    }
}

#[test]
fn an_archive_glob_cannot_make_a_live_private_declaration_public() {
    let consumer = "fn inspect(e: app.outer.Failure) -> Int { match e { app.outer.Failure.Absent => 1, app.outer.Failure.Bad(_) => 2 } }";
    for (owner_source, expected) in [
        ("type Packet is { public body: Bool };", "VisibilityError"),
        ("public mount core.absent.{Packet};", "TypeNotFound"),
    ] {
        let errors = check_with_modules(
            owner_source,
            "app.main",
            consumer,
            metadata(OWNER, KEY),
            false,
            &[("app.outer", "mount core.mixed.defining.*; public type Failure is Absent | Bad(Packet);")],
        );
        assert!(errors.iter().any(|error| error.contains(expected)), "{owner_source}: {errors:?}");
    }
}

fn nested_packet_pattern(
    owner: &str,
    split_path: bool,
    tag: &str,
) -> Result<verum_types::Type, String> {
    use verum_ast::{Ident, Path, PathSegment, Span};
    use verum_types::Type;
    use verum_types::context::TypeScheme;
    use verum_types::core_metadata::{GenericParam, VariantCase, VariantPayload};

    let mut data = metadata(OWNER, KEY);
    let packet = data.types.get_mut(&Text::from(KEY)).unwrap();
    packet.generic_params = ["Unused", "Payload"]
        .into_iter()
        .map(|name| GenericParam {
            name: name.into(),
            bounds: List::new(),
            default: None,
            type_bounds: List::new(),
            pid: None,
        })
        .collect();
    packet.kind = TypeDescriptorKind::Variant {
        cases: [VariantCase {
            name: "Reply".into(),
            payload: Some(VariantPayload::Tuple(
                ["Payload".into()].into_iter().collect(),
            )),
        }]
        .into_iter()
        .collect(),
    };
    // The flat type is a record from a different owner.
    data.types
        .get_mut(&Text::from("Packet"))
        .unwrap()
        .origin_module_path = Some("core.other".into());
    let mut checker = TypeChecker::new_with_core(Arc::new(data));
    checker.register_primitives();
    let qualified = format!("{owner}.Packet");
    let span = Span::default();
    let path = if split_path {
        Path::new(
            qualified
                .split('.')
                .map(|part| PathSegment::Name(Ident::new(part, span)))
                .collect(),
            span,
        )
    } else {
        Path::single(Ident::new(qualified, span))
    };
    let nominal = Type::Named {
        path,
        args: [Type::int(), Type::text()].into_iter().collect(),
    };
    let outer = Type::Variant([("Payload".into(), nominal)].into_iter().collect());
    checker
        .context_mut()
        .env
        .insert("value", TypeScheme::mono(outer));
    let source = format!("match value {{ Payload(Packet.{tag}(v)) => v, _ => \"default\" }}");
    let expr = verum_fast_parser::Parser::new(&source)
        .parse_expr()
        .unwrap();
    checker
        .synth_expr(&expr)
        .map(|result| result.ty)
        .map_err(|error| error.to_string())
}

#[test]
fn nested_archived_variant_pattern_uses_its_declaring_owner_and_payload_parameter() {
    for split in [false, true] {
        assert_eq!(
            nested_packet_pattern(OWNER, split, "Reply"),
            Ok(verum_types::Type::text())
        );
        assert!(nested_packet_pattern(OWNER, split, "Missing").is_err());
        assert!(nested_packet_pattern("core.other", split, "Reply").is_err());
    }
}

#[test]
fn imported_clone_uses_resource_and_layout_from_the_same_declaration() {
    let model = "public type Code is (Text); public type Role is | Up | Down;
        public type Entry is { role: Role, code: Text };";
    for discipline in ["", "affine "] {
        let other = format!("public type {discipline}Role is | Up | Down; public type Cell is {{ role: Role }};");
        let sources = [("project.model", model), ("project.other", other.as_str())];
        let consumer = "mount project.model.{Role};
            fn copy_constructed() -> project.model.Role { let v = Role.Up; v.clone() }
            fn copy(e: &project.model.Entry) -> project.model.Entry { e.clone() }
            fn code(e: &project.model.Code) -> project.model.Code { e.clone() }
            fn again(e: &project.model.Entry) -> project.model.Entry { e.clone() }
            fn copy_role(e: &project.model.Role) -> project.model.Role { e.clone() }";
        let messages = check_with_modules("", "app", consumer, CoreMetadata::default(), false, &sources);
        assert!(messages.is_empty(), "{messages:?}");
        let consumer = "fn copy(e: &project.other.Cell) -> project.other.Cell { e.clone() }
            fn copy_role(e: &project.other.Role) -> project.other.Role { e.clone() }";
        let messages = check_with_modules("", "app", consumer, CoreMetadata::default(), false, &sources);
        if discipline.is_empty() {
            assert!(messages.is_empty(), "{messages:?}");
        } else {
            assert_eq!(messages.iter().filter(|m| m.contains("implicit clone")).count(), 2, "{messages:?}");
        }
    }
}

fn check_consumer_only(
    caller: &str,
    consumer: &str,
    metadata: CoreMetadata,
    eager: bool,
) -> List<Text> {
    let metadata = Arc::new(metadata);
    let mut checker = if eager {
        TypeChecker::new_with_core_eager(metadata)
    } else {
        TypeChecker::new_with_core(metadata)
    };
    checker.register_primitives();
    checker.set_current_module_path(caller);
    let mut registry = ModuleRegistry::new();
    let file = FileId::new(1);
    let ast = FastParser::new()
        .parse_module_str(consumer, file)
        .expect("fixture grammar");
    let path = ModulePath::from_str(caller);
    let id = ModuleId::new(1);
    let mut module = ModuleInfo::new(id, path.clone(), ast.clone(), file, consumer.into());
    module.exports = extract_exports_from_module(&ast, id, &path).expect("fixture exports");
    registry.register(module);
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    for item in &ast.items {
        if let ItemKind::Mount(_) = &item.kind {
            if let Err(error) = checker.check_item(item) {
                errors.push(format!("{error:?}").into());
            }
        }
    }
    for item in &ast.items {
        if let ItemKind::Function(function) = &item.kind {
            if let Err(error) = checker.register_function_signature(function) {
                errors.push(format!("{error:?}").into());
            }
        }
    }
    for item in &ast.items {
        if !matches!(&item.kind, ItemKind::Mount(_)) {
            if let Err(error) = checker.check_item(item) {
                errors.push(format!("{error:?}").into());
            }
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

fn private_metadata(declaring_owner: &str, indexed_key: &str) -> CoreMetadata {
    let mut md = metadata(declaring_owner, indexed_key);
    for desc in md.types.values_mut() {
        desc.is_public = false;
    }
    serde_json::from_slice(&serde_json::to_vec(&md).unwrap()).unwrap()
}

#[test]
fn private_legacy_metadata_descriptor_enforces_visibility_across_lazy_and_eager_cells() {
    let private_md = private_metadata(OWNER, KEY);
    let public_md = metadata(OWNER, KEY);

    for eager in [false, true] {
        // 1. Positive controls: public descriptor works bare, qualified, named, renamed, and glob.
        for src in [
            "fn probe(value: &Packet) -> Int { value.body }",
            "fn probe(value: &core.mixed.defining.Packet) -> Int { value.body }",
            "mount core.mixed.defining.{Packet};\nfn probe(value: &Packet) -> Int { value.body }",
            "mount core.mixed.defining.{Packet as P};\nfn probe(value: &P) -> Int { value.body }",
            "mount core.mixed.defining.*;\nfn probe(value: &Packet) -> Int { value.body }",
        ] {
            let errs = check_consumer_only("core.consumer", src, public_md.clone(), eager);
            assert!(errs.is_empty(), "public positive failed eager={eager} src={src}: {errs:?}");
        }

        // 2. Owner-local positive controls: defining owner can still use its own private type
        //    both qualified and bare, in both lazy and eager modes.
        for src in [
            "fn probe(value: &core.mixed.defining.Packet) -> Int { value.body }",
            "fn probe(value: &Packet) -> Int { value.body }",
        ] {
            let errs = check_consumer_only(OWNER, src, private_md.clone(), eager);
            assert!(errs.is_empty(), "owner positive failed eager={eager} src={src}: {errs:?}");
        }

        // 3. Unrelated consumer: bare private name must fail TypeNotFound (never minted in eager).
        let bare_errs = check_consumer_only(
            "core.consumer",
            "fn probe(value: &Packet) -> Int { value.body }",
            private_md.clone(),
            eager,
        );
        assert!(
            bare_errs.iter().any(|e| e.contains("TypeNotFound")),
            "private bare must be TypeNotFound eager={eager}: {bare_errs:?}"
        );

        // 4. Unrelated consumer: exact qualified path must fail VisibilityError.
        let qual_errs = check_consumer_only(
            "core.consumer",
            "fn probe(value: &core.mixed.defining.Packet) -> Int { value.body }",
            private_md.clone(),
            eager,
        );
        assert!(
            qual_errs.iter().any(|e| e.contains("VisibilityError")),
            "private qualified must be VisibilityError eager={eager}: {qual_errs:?}"
        );

        // 5. Unrelated consumer: import-only named/renamed mount (even when unused!) must fail
        //    with VisibilityError (independent of missing-item ImportItemNotFound).
        for mount_src in [
            "mount core.mixed.defining.{Packet};",
            "mount core.mixed.defining.Packet;",
            "mount core.mixed.defining.{Packet as SecretP};",
        ] {
            let mount_errs = check_consumer_only("core.consumer", mount_src, private_md.clone(), eager);
            assert!(
                mount_errs.iter().any(|e| e.contains("VisibilityError")),
                "private mount must fail VisibilityError eager={eager} src={mount_src}: {mount_errs:?}"
            );
            let empty_source_errs = check("", "core.consumer", mount_src, private_md.clone(), eager);
            assert!(
                empty_source_errs.iter().any(|e| e.contains("VisibilityError")),
                "empty-source private mount must fail VisibilityError eager={eager} src={mount_src}: {empty_source_errs:?}"
            );
        }

        // 6. Unrelated consumer: glob mount must NOT bind private types.
        let glob_errs = check_consumer_only(
            "core.consumer",
            "mount core.mixed.defining.*;\nfn probe(value: &Packet) -> Int { value.body }",
            private_md.clone(),
            eager,
        );
        assert!(
            glob_errs.iter().any(|e| e.contains("TypeNotFound")),
            "glob must not bind private Packet eager={eager}: {glob_errs:?}"
        );

        // 7. Independent missing vs private-existing diagnostic controls.
        let missing_errs = check_consumer_only(
            "core.consumer",
            "mount core.mixed.defining.{Missing};",
            private_md.clone(),
            eager,
        );
        assert!(
            missing_errs.iter().any(|e| e.contains("ImportItemNotFound"))
                && !missing_errs.iter().any(|e| e.contains("VisibilityError"))
                && !missing_errs.iter().any(|e| e.contains("\"Packet\"")),
            "missing item must fail ImportItemNotFound without leaking private Packet in available_items eager={eager}: {missing_errs:?}"
        );
        let unknown_mod_errs = check_consumer_only(
            "core.consumer",
            "mount core.nonexistent.{Packet};",
            private_md.clone(),
            eager,
        );
        assert!(
            unknown_mod_errs.iter().any(|e| e.contains("ImportModuleNotFound")),
            "unknown module must fail ImportModuleNotFound eager={eager}: {unknown_mod_errs:?}"
        );
    }
}

#[test]
fn decoded_source_sidecar_and_private_public_homonyms_agree_across_lazy_and_eager() {
    // Parse a real private source declaration to populate `source_declaration`
    // and serialize/deserialize through CoreMetadata JSON wire format.
    let parsed_priv = FastParser::new()
        .parse_module_str("type Packet is { public secret: Bool };", FileId::new(10))
        .expect("parse private Packet");
    let priv_decl = parsed_priv
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Type(td) => Some(td.clone()),
            _ => None,
        })
        .expect("private TypeDecl");

    let mut md = CoreMetadata::default();
    let hidden_desc = TypeDescriptor {
        source_declaration: Some(priv_decl),
        name: "Packet".into(),
        module_path: "archive.bundle".into(),
        origin_module_path: Some("core.hidden".into()),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Record {
            fields: List::from_iter([FieldDescriptor {
                name: "secret".into(),
                ty: "Bool".into(),
                is_public: true,
                declared_visibility: Some(Visibility::Public),
            }]),
        },
        size: Some(1),
        alignment: Some(1),
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: false,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    let public_desc = TypeDescriptor {
        source_declaration: None,
        name: "Packet".into(),
        module_path: "archive.bundle".into(),
        origin_module_path: Some("core.visible".into()),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Record {
            fields: List::from_iter([FieldDescriptor {
                name: "body".into(),
                ty: "Int".into(),
                is_public: true,
                declared_visibility: Some(Visibility::Public),
            }]),
        },
        size: Some(8),
        alignment: Some(8),
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    // Private homonym occupies the flat bare slot first (mirroring archive collision order).
    md.types.insert("Packet".into(), hidden_desc.clone());
    md.types.insert("core.hidden.Packet".into(), hidden_desc);
    md.types.insert("core.visible.Packet".into(), public_desc);
    md.type_declaration_order.push("core.hidden.Packet".into());
    md.type_declaration_order.push("core.visible.Packet".into());
    let md: CoreMetadata = serde_json::from_slice(&serde_json::to_vec(&md).unwrap()).unwrap();

    for eager in [false, true] {
        // Bare `Packet` resolves to the public homonym `core.visible.Packet` (`body: Int`),
        // NOT the private `core.hidden.Packet` (`secret: Bool`).
        let ok_bare = check_consumer_only(
            "core.consumer",
            "fn probe(value: &Packet) -> Int { value.body }",
            md.clone(),
            eager,
        );
        assert!(ok_bare.is_empty(), "public homonym must win bare slot eager={eager}: {ok_bare:?}");

        let bad_bare = check_consumer_only(
            "core.consumer",
            "fn probe(value: &Packet) -> Bool { value.secret }",
            md.clone(),
            eager,
        );
        assert!(!bad_bare.is_empty(), "private homonym field must not be visible on bare Packet eager={eager}");

        // Direct, renamed, and glob mounts of the public owner succeed with exact owner field.
        for src in [
            "mount core.visible.{Packet};\nfn probe(value: &Packet) -> Int { value.body }",
            "mount core.visible.{Packet as Vis};\nfn probe(value: &Vis) -> Int { value.body }",
            "mount core.visible.*;\nfn probe(value: &Packet) -> Int { value.body }",
        ] {
            let errs = check_consumer_only("core.consumer", src, md.clone(), eager);
            assert!(errs.is_empty(), "public owner mount failed eager={eager} src={src}: {errs:?}");
        }

        // Direct, renamed, and qualified access to the private owner are refused with VisibilityError.
        for src in [
            "mount core.hidden.{Packet};",
            "mount core.hidden.{Packet as Hid};",
            "fn probe(value: &core.hidden.Packet) -> Bool { value.secret }",
        ] {
            let errs = check_consumer_only("core.consumer", src, md.clone(), eager);
            assert!(
                errs.iter().any(|e| e.contains("VisibilityError")),
                "private source-sidecar owner must fail VisibilityError eager={eager} src={src}: {errs:?}"
            );
        }

        // Defining owner of the private source-sidecar can still use it.
        let owner_ok = check_consumer_only(
            "core.hidden",
            "fn probe(value: &core.hidden.Packet) -> Bool { value.secret }",
            md.clone(),
            eager,
        );
        assert!(owner_ok.is_empty(), "private sidecar owner positive failed eager={eager}: {owner_ok:?}");
    }
}

#[test]
fn private_metadata_carrier_remains_usable_via_inferred_public_result_and_aliases_respect_visibility() {
    use verum_types::core_metadata::FunctionDescriptor;

    let mut md = private_metadata(OWNER, KEY);
    // Add a public function returning the private carrier `core.mixed.defining.Packet`.
    let make_fn = FunctionDescriptor {
        name: "make_packet".into(),
        module_path: OWNER.into(),
        origin_module_path: Some(OWNER.into()),
        source_signature: None,
        generic_params: List::new(),
        params: List::new(),
        return_type: KEY.into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: None,
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: None,
    };
    md.functions
        .insert(format!("{OWNER}.make_packet").into(), make_fn);

    // Also add one private alias and one public alias.
    let priv_alias = TypeDescriptor {
        source_declaration: None,
        name: "HiddenAlias".into(),
        module_path: "archive.bundle".into(),
        origin_module_path: Some(OWNER.into()),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Alias {
            target: "Int".into(),
        },
        size: Some(8),
        alignment: Some(8),
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: false,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    let pub_alias = TypeDescriptor {
        name: "OpenAlias".into(),
        is_public: true,
        ..priv_alias.clone()
    };
    md.types.insert("HiddenAlias".into(), priv_alias.clone());
    md.types
        .insert(format!("{OWNER}.HiddenAlias").into(), priv_alias);
    md.types.insert("OpenAlias".into(), pub_alias.clone());
    md.types
        .insert(format!("{OWNER}.OpenAlias").into(), pub_alias);
    md.type_declaration_order
        .push(format!("{OWNER}.HiddenAlias").into());
    md.type_declaration_order
        .push(format!("{OWNER}.OpenAlias").into());
    let mut md: CoreMetadata = serde_json::from_slice(&serde_json::to_vec(&md).unwrap()).unwrap();
    md.version = verum_types::core_metadata::CORE_METADATA_VERSION;

    for eager in [false, true] {
        // Inferred result of a public function returning a private carrier remains usable
        // without naming the private type.
        let inferred_ok = check_consumer_only(
            "core.consumer",
            "mount core.mixed.defining.{make_packet};\nfn use_inferred() -> Int { let p = make_packet(); p.body }",
            md.clone(),
            eager,
        );
        assert!(
            inferred_ok.is_empty(),
            "inferred private carrier from public fn must remain usable eager={eager}: {inferred_ok:?}"
        );

        // Public alias works bare & mounted; private alias is refused bare & mounted.
        let pub_alias_ok = check_consumer_only(
            "core.consumer",
            "fn ok(x: OpenAlias) -> Int { x }",
            md.clone(),
            eager,
        );
        assert!(pub_alias_ok.is_empty(), "public alias failed eager={eager}: {pub_alias_ok:?}");

        let priv_alias_bare = check_consumer_only(
            "core.consumer",
            "fn bad(x: HiddenAlias) -> Int { x }",
            md.clone(),
            eager,
        );
        assert!(
            priv_alias_bare.iter().any(|e| e.contains("TypeNotFound")),
            "private alias must not be minted bare eager={eager}: {priv_alias_bare:?}"
        );

        let priv_alias_mount = check_consumer_only(
            "core.consumer",
            "mount core.mixed.defining.{HiddenAlias};",
            md.clone(),
            eager,
        );
        assert!(
            priv_alias_mount.iter().any(|e| e.contains("VisibilityError")),
            "private alias mount must fail VisibilityError eager={eager}: {priv_alias_mount:?}"
        );
    }

    // Verify sharded VRMETA2 index preserves identical private/public directory
    // and own-surface visibility decisions, AND verify exact owner & scheme
    // resolution on an owner-local probe versus unrelated public homonym.
    let sharded_bytes =
        verum_types::core_metadata_index::encode_metadata_v2(&md).expect("encode VRMETA2 bytes");
    let sharded_index =
        verum_types::core_metadata_index::CoreMetadataIndex::open_owned(Arc::from(sharded_bytes))
            .expect("open VRMETA2 index");
    assert_eq!(
        sharded_index.type_dir_entry(KEY).map(|e| e.is_public),
        Some(false),
        "private Packet must remain is_public=false in VRMETA2 directory"
    );
    assert!(
        sharded_index
            .own_surface_types()
            .and_then(|m| m.get(&Text::from(OWNER)))
            .is_some_and(|names| {
                names.iter().any(|n| n.as_str() == "OpenAlias")
                    && !names.iter().any(|n| n.as_str() == "Packet")
                    && !names.iter().any(|n| n.as_str() == "HiddenAlias")
            }),
        "VRMETA2 own_surface_types must advertise OpenAlias and exclude private Packet/HiddenAlias"
    );
    assert!(
        sharded_index
            .alias_summaries()
            .is_some_and(|summaries| {
                summaries.iter().any(|s| s.key.as_str() == "OpenAlias")
                    && !summaries.iter().any(|s| s.key.as_str() == "HiddenAlias")
            }),
        "VRMETA2 alias_summaries must include OpenAlias and exclude private HiddenAlias"
    );

    // Exact scheme & canonical owner assertion on both lazy and eager TypeChecker
    // when calling `make_packet` (private carrier) from an unrelated consumer.
    for eager in [false, true] {
        let mut checker = if eager {
            TypeChecker::new_with_core_eager(Arc::new(md.clone()))
        } else {
            TypeChecker::new_with_core(Arc::new(md.clone()))
        };
        checker.register_primitives();
        checker.set_current_module_path("core.consumer");
        let src = "mount core.mixed.defining.{make_packet};\nfn pass_through() { let p = make_packet(); let _ = p.body; }";
        let ast = FastParser::new()
            .parse_module_str(src, FileId::new(20))
            .expect("parse consumer");
        checker.register_stdlib_types_for_module(&ast);
        for item in &ast.items {
            if let ItemKind::Mount(_) = &item.kind {
                checker.check_item(item).expect("mount public make_packet");
            }
        }
        let make_scheme = checker
            .context_mut()
            .env
            .lookup("make_packet")
            .expect("make_packet scheme bound")
            .clone();
        let ret_rendered = format!("{}", make_scheme.ty);
        assert!(
            ret_rendered.contains(KEY),
            "make_packet scheme must preserve exact canonical owner {KEY}, got {ret_rendered} (eager={eager})"
        );
        assert!(
            checker.context_mut().lookup_type("Packet").is_none(),
            "private Packet must never be minted into bare flat type_defs (eager={eager})"
        );
        assert!(
            checker.context_mut().lookup_type("HiddenAlias").is_none(),
            "private HiddenAlias must never be minted into bare flat type_defs (eager={eager})"
        );
    }
}
