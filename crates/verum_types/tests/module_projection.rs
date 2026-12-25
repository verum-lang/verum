use verum_common::{List, ResourceDiscipline, Set, Text};
use verum_modules::{ExportKind, ModuleId, ModuleInfo};
use verum_types::{core_metadata::*, module_projection::project_modules};

fn ty(name: &str, entry: &str, origin: Option<&str>, public: bool) -> TypeDescriptor {
    TypeDescriptor {
        source_declaration: None,
        name: name.into(),
        module_path: entry.into(),
        origin_module_path: origin.map(Text::from),
        generic_params: List::new(),
        kind: TypeDescriptorKind::Record {
            fields: List::new(),
        },
        size: None,
        alignment: None,
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
        is_public: public,
    }
}
fn function(name: &str, entry: &str, origin: Option<&str>, public: bool) -> FunctionDescriptor {
    FunctionDescriptor {
        source_signature: None,
        name: name.into(),
        module_path: entry.into(),
        origin_module_path: origin.map(Text::from),
        generic_params: List::new(),
        params: List::new(),
        return_type: "Int".into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: None,
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: public,
        explicit_type_param_ids: None,
    }
}
fn project(metadata: &CoreMetadata, scope: Option<&Set<Text>>) -> List<ModuleInfo> {
    let mut id = 10;
    project_modules(metadata, scope, |_| {
        id += 1;
        ModuleId::new(id)
    })
    .unwrap()
}
fn module<'a>(modules: &'a [ModuleInfo], path: &str) -> &'a ModuleInfo {
    modules
        .iter()
        .find(|m| m.path.to_string() == path)
        .unwrap_or_else(|| panic!("missing {path}"))
}

#[test]
fn empty_projected_owner_still_invalidates_observed_library_preparation() {
    use std::sync::Arc;
    use verum_modules::ModuleRegistry;
    use verum_types::TypeChecker;

    let mut metadata = CoreMetadata::default();
    let owner = "portable.units";
    metadata
        .types
        .insert("Measure".into(), ty("Measure", owner, None, true));
    let modules = project(&metadata, None);
    let projected = module(&modules, owner);
    assert!(projected.ast.items.is_empty());
    let library = [(Text::from(owner), Arc::new(projected.ast.clone()))];
    let mut registry = ModuleRegistry::new();
    for info in modules {
        registry.register(info);
    }
    let (observed, reads) = registry.observe_snapshot();
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_current_module_path("consumer.main");
    checker.set_module_registry_direct(observed);
    checker.prepare_source_library_implementations(&library);
    assert_eq!(checker.current_module_path().as_str(), "consumer.main");
    assert!(reads.unchanged(&registry));
    assert!(!reads.unchanged(&ModuleRegistry::new()));
}

#[test]
fn imported_placeholders_do_not_hide_or_create_local_diagnostics() {
    use verum_ast::{FileId, Span};
    use verum_fast_parser::VerumParser;
    use verum_types::{Type, TypeChecker, TypeError};

    let parse = |source: &str| {
        VerumParser::new()
            .parse_module_str(source, FileId::new(1))
            .unwrap()
    };
    let mut checker = TypeChecker::with_minimal_context();
    checker.register_primitives();
    checker.set_current_module_path("consumer.main");
    checker.register_type_for_testing(
        "Imported",
        Type::Placeholder {
            name: "Pending".into(),
            span: Span::dummy(),
        },
    );
    let script = parse("fn need() using [MissingConsumerContext] {} fn main() {}");
    assert!(checker.prepare_module_types(&script).is_empty());
    let issues = checker.prepare_module_values(&script);
    assert!(
        matches!(
            issues.as_slice(),
            [TypeError::UndefinedContext { name, .. }] if name == "MissingConsumerContext"
        ),
        "{issues:?}"
    );
    assert!(matches!(
        checker.verify_no_placeholders().as_slice(),
        [TypeError::UnresolvedPlaceholder { name, .. }] if name == "Pending"
    ));

    let broken = parse("type Local is { value: Missing };");
    let issues = checker.prepare_module_types(&broken);
    assert!(
        issues.iter().any(|error| matches!(
            error, TypeError::TypeNotFound { name, .. } if name == "Missing"
        )),
        "{issues:?}"
    );
    assert!(!issues.iter().any(|error| matches!(
        error, TypeError::UnresolvedPlaceholder { name, .. } if name == "Pending"
    )));
}

#[test]
fn bare_metadata_index_requires_exact_declaration_owner_when_mounted() {
    use std::sync::Arc;
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_modules::ModuleRegistry;
    use verum_types::{TypeChecker, TypeError};

    let mut metadata = CoreMetadata::default();
    let mut descriptor = ty("Count", "portable.units", None, true);
    descriptor.kind = TypeDescriptorKind::Alias {
        target: "Int".into(),
    };
    metadata.types.insert("Count".into(), descriptor);
    let mut registry = ModuleRegistry::new();
    for info in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(info);
    }
    let source = "mount portable.units.{Count as Local}; fn read(value: Local) -> Int { value }";
    let ast = VerumParser::new()
        .parse_module_str(source, FileId::new(1))
        .unwrap();
    for foreign_owner in [false, true] {
        let mut candidate = metadata.clone();
        if foreign_owner {
            candidate
                .types
                .get_mut(&"Count".into())
                .unwrap()
                .module_path = "different.units".into();
        }
        let mut checker = TypeChecker::new_with_core(Arc::new(candidate));
        checker.set_module_registry_direct(registry.deep_clone());
        checker.set_current_module_path("consumer.main");
        checker.register_builtins();
        let mut errors = checker.prepare_module_declarations(&ast);
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
        errors.extend(checker.take_deferred_errors());
        if foreign_owner {
            assert!(
                errors.iter().any(|error| matches!(error,
                    TypeError::ImportItemNotFound { item_name, module_path, .. }
                        if item_name == "Count" && module_path == "portable.units"
                )),
                "a public surface cannot authorize a foreign bare descriptor: {errors:?}"
            );
        } else {
            assert!(errors.is_empty(), "{errors:?}");
        }
    }
}

#[test]
fn metadata_mount_fallbacks_preserve_declared_visibility() {
    use std::sync::Arc;
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_modules::ModuleRegistry;
    use verum_types::{TypeChecker, TypeError};

    for kind in ["type", "function", "constant", "static"] {
        for public in [false, true] {
            // The static metadata channel contains public declarations only.
            if kind == "static" && !public {
                continue;
            }
            for renamed in [false, true] {
                for qualified_type_index in [false, true] {
                    let mut metadata = CoreMetadata::default();
                    if kind == "type" {
                        let mut descriptor = ty("Entry", "portable.units", None, public);
                        descriptor.kind = TypeDescriptorKind::Alias {
                            target: "Int".into(),
                        };
                        let key = if qualified_type_index {
                            "portable.units.Entry"
                        } else {
                            "Entry"
                        };
                        metadata.types.insert(key.into(), descriptor);
                    } else if kind == "static" {
                        metadata.statics.insert(
                            "portable.units.Entry".into(),
                            StaticDescriptor {
                                name: "Entry".into(),
                                module_path: "portable.units".into(),
                                ty: "Int".into(),
                                is_mut: false,
                            },
                        );
                    } else {
                        let mut descriptor = function("Entry", "portable.units", None, public);
                        descriptor.is_const = kind == "constant";
                        metadata
                            .functions
                            .insert("portable.units.Entry".into(), descriptor);
                    }
                    let mut registry = ModuleRegistry::new();
                    for info in
                        project_modules(&metadata, None, |_| registry.allocate_id()).unwrap()
                    {
                        registry.register(info);
                    }
                    let source = if renamed {
                        "mount portable.units.{Entry as Local};"
                    } else {
                        "mount portable.units.{Entry};"
                    };
                    let ast = VerumParser::new()
                        .parse_module_str(source, FileId::new(1))
                        .unwrap();
                    let mut checker = TypeChecker::new_with_core(Arc::new(metadata));
                    checker.set_module_registry_direct(registry);
                    checker.set_current_module_path("consumer.main");
                    checker.register_builtins();
                    let errors = checker.prepare_module_declarations(&ast);
                    let binding = if renamed { "Local" } else { "Entry" };
                    if public {
                        assert!(errors.is_empty(), "{kind}, renamed={renamed}: {errors:?}");
                        assert!(
                            checker.resolved_type(binding).is_some()
                                || checker.ctx_env_lookup(binding).is_some(),
                            "unbound {kind} {binding}"
                        );
                    } else {
                        let [error] = errors.as_slice() else {
                            panic!(
                                "expected one refusal for private {kind} as {binding}: {errors:?}"
                            );
                        };
                        // The type descriptor carries an explicit visibility decision.
                        // Private values without source signatures are absent from the
                        // public export table, including its suggestion list.
                        match (kind, error) {
                            (
                                "type",
                                TypeError::VisibilityError {
                                    name,
                                    visibility,
                                    module_path,
                                    ..
                                },
                            ) => {
                                assert_eq!(name, "Entry");
                                assert_eq!(visibility, "private");
                                assert_eq!(module_path, "portable.units");
                            }
                            (
                                "function" | "constant",
                                TypeError::ImportItemNotFound {
                                    item_name,
                                    module_path,
                                    available_items,
                                    ..
                                },
                            ) => {
                                assert_eq!(item_name, "Entry");
                                assert_eq!(module_path, "portable.units");
                                assert!(available_items.is_empty());
                            }
                            _ => panic!(
                                "unexpected refusal for private {kind} as {binding}: {error:?}"
                            ),
                        }
                        let span = error.span();
                        assert_eq!(span.file_id, FileId::new(1));
                        assert_eq!(
                            source.get(span.start as usize..span.end as usize),
                            Some("Entry")
                        );
                        assert!(
                            checker.resolved_type(binding).is_none()
                                && checker.ctx_env_lookup(binding).is_none(),
                            "private {kind} leaked as {binding}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn exact_library_namespace_wins_over_core_prefix_alias() {
    use std::sync::Arc;
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_modules::ModuleRegistry;
    use verum_types::TypeChecker;
    let mut metadata = CoreMetadata::default();
    for (owner, target) in [("portable.units", "Int"), ("core.portable.units", "Bool")] {
        let mut descriptor = ty("Count", owner, None, true);
        descriptor.kind = TypeDescriptorKind::Alias {
            target: target.into(),
        };
        metadata
            .types
            .insert(format!("{owner}.Count").into(), descriptor);
    }
    let mut registry = ModuleRegistry::new();
    for info in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(info);
    }
    for (owner, target, accepted) in [
        ("portable.units", "Int", true),
        ("core.portable.units", "Bool", true),
        ("portable.units", "Bool", false),
        ("core.portable.units", "Int", false),
    ] {
        let source =
            format!("mount {owner}.{{Count}}; fn read(value: Count) -> {target} {{ value }}");
        let ast = VerumParser::new()
            .parse_module_str(&source, FileId::new(1))
            .unwrap();
        let mut checker = TypeChecker::new_with_core(Arc::new(metadata.clone()));
        checker.set_module_registry_direct(registry.deep_clone());
        checker.set_current_module_path("consumer.main");
        checker.register_builtins();
        let mut errors = checker.prepare_module_declarations(&ast);
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
        errors.extend(checker.take_deferred_errors());
        assert_eq!(errors.is_empty(), accepted, "{source}: {errors:?}");
    }
}

#[test]
fn descriptor_identity_ignores_lookup_aliases_and_keeps_exact_source_owner() {
    let mut metadata = CoreMetadata::default();
    let descriptor = ty("Packet", "lib", Some("lib.source"), true);
    for key in ["Packet", "lib.Packet", "lib.source.Packet"] {
        metadata.types.insert(key.into(), descriptor.clone());
    }
    metadata
        .types
        .insert("Other".into(), ty("Packet", "lib", Some("lib.other"), true));
    metadata.functions.insert(
        "lib.source.answer".into(),
        function("answer", "lib", Some("lib.source"), true),
    );
    metadata.functions.insert(
        "answer".into(),
        metadata
            .functions
            .get(&Text::from("lib.source.answer"))
            .unwrap()
            .clone(),
    );
    let modules = project(&metadata, None);
    let source = module(&modules, "lib.source");
    assert_eq!(source.exports.len(), 2);
    assert_eq!(source.exports.module_path(), Some(&source.path));
    assert!(source.exports.is_visible_from_path(
        &"Packet".into(),
        &verum_modules::ModulePath::from_str("consumer.main"),
    ));
    assert_eq!(
        source.exports.get(&"Packet".into()).unwrap().source_module,
        source.id
    );
    assert!(
        modules.iter().all(|m| m.path.to_string() != "lib"),
        "archive entry must not grant exports"
    );
    assert_ne!(module(&modules, "lib.other").id, source.id);
}

#[test]
fn entry_owned_declarations_and_evidenced_umbrella_reexports_remain_available() {
    let mut metadata = CoreMetadata::default();
    metadata
        .types
        .insert("Direct".into(), ty("Direct", "lib", None, true));
    metadata.types.insert(
        "Packet".into(),
        ty("Packet", "lib", Some("lib.source"), true),
    );
    metadata.module_reexports.insert(
        "lib".into(),
        List::from_iter([("Packet".into(), "Packet".into(), "lib.source".into())]),
    );
    let modules = project(&metadata, None);
    let umbrella = module(&modules, "lib");
    assert!(umbrella.exports.get(&"Direct".into()).is_some());
    let alias = umbrella.exports.get(&"Packet".into()).unwrap();
    assert_eq!(alias.source_module, module(&modules, "lib.source").id);
    assert_eq!(alias.original_name.as_deref(), Some("Packet"));
}

#[test]
fn qualified_free_functions_do_not_turn_methods_into_module_functions() {
    let mut metadata = CoreMetadata::default();
    for name in [
        "owner.answer",
        "owner::legacy",
        "Thing.method",
        "owner.Thing.method",
        "owner.child.function",
        "work$closure$0",
    ] {
        metadata
            .functions
            .insert(name.into(), function(name, "owner", None, true));
    }
    let mut method = function("hidden_method", "owner", None, true);
    method.parent_type = Some("Thing".into());
    metadata
        .functions
        .insert("Thing.hidden_method".into(), method);
    let modules = project(&metadata, None);
    let exports = &module(&modules, "owner").exports;
    assert_eq!(exports.len(), 2);
    assert!(exports.get(&"answer".into()).is_some());
    assert!(exports.get(&"legacy".into()).is_some());
    assert!(exports.get(&"method".into()).is_none());
}

#[test]
fn private_sum_constructors_do_not_conflict_with_public_source_exports() {
    let mut metadata = CoreMetadata::default();
    for (name, public) in [("VerifierError", true), ("BackendReply", false)] {
        let mut descriptor = ty(name, "bundle", Some("owner"), public);
        descriptor.kind = TypeDescriptorKind::Variant {
            cases: List::from_iter([VariantCase {
                name: "Arity".into(),
                payload: Some(VariantPayload::Tuple(List::from_iter(["Int".into()]))),
            }]),
        };
        metadata.types.insert(name.into(), descriptor);
    }
    let modules = project(&metadata, None);
    let exports = &module(&modules, "owner").exports;
    assert_eq!(exports.len(), 2);
    assert_eq!(
        exports.get(&"Arity".into()).unwrap().kind,
        ExportKind::Function
    );
    assert!(exports.get(&"BackendReply".into()).is_none());
    assert!(
        modules
            .iter()
            .all(|module| module.path.to_string() != "bundle")
    );
}

#[test]
fn context_source_declaration_owns_its_lowered_type_surface() {
    let mut metadata = CoreMetadata::default();
    metadata
        .types
        .insert("Timing".into(), ty("Timing", "owner", None, true));
    let mut context = verum_ast::ContextDecl::synthetic();
    context.name = verum_ast::Ident::new("Timing", verum_ast::Span::dummy());
    metadata.context_decl_nodes.insert("Timing".into(), context);
    metadata
        .context_declaring_modules
        .insert("Timing".into(), "owner".into());
    let modules = project(&metadata, None);
    let exports = &module(&modules, "owner").exports;
    assert_eq!(exports.len(), 1);
    assert_eq!(
        exports.get(&"Timing".into()).unwrap().kind,
        ExportKind::Context
    );
}

#[test]
fn private_declarations_and_protocols_cannot_be_elevated_by_reexports() {
    let mut metadata = CoreMetadata::default();
    let mut protocol = ty("SecretProtocol", "owner", None, false);
    protocol.kind = TypeDescriptorKind::Protocol {
        super_protocols: List::new(),
        associated_types: List::new(),
        required_methods: List::new(),
        default_methods: List::new(),
    };
    metadata.types.insert("SecretProtocol".into(), protocol);
    metadata
        .functions
        .insert("hidden".into(), function("hidden", "owner", None, false));
    metadata.module_reexports.insert(
        "facade".into(),
        List::from_iter([
            (
                "PublicProtocol".into(),
                "SecretProtocol".into(),
                "owner".into(),
            ),
            ("visible".into(), "hidden".into(), "owner".into()),
        ]),
    );
    let modules = project(&metadata, None);
    let owner = module(&modules, "owner");
    assert!(owner.exports.public_exports().next().is_none());
    assert!(owner.exports.get(&"hidden".into()).is_none());
    assert!(module(&modules, "facade").exports.is_empty());
}

#[test]
fn renamed_reexport_chains_keep_the_original_declaration_and_ignore_cycles() {
    let mut metadata = CoreMetadata::default();
    metadata
        .functions
        .insert("answer".into(), function("answer", "origin", None, true));
    for i in 0..40 {
        let (source, original) = if i == 0 {
            ("origin".into(), "answer".into())
        } else {
            (format!("hop{}", i - 1), format!("alias{}", i - 1))
        };
        metadata.module_reexports.insert(
            format!("hop{i}").into(),
            List::from_iter([(format!("alias{i}").into(), original.into(), source.into())]),
        );
    }
    metadata.module_reexports.insert(
        "cycle_a".into(),
        List::from_iter([("x".into(), "x".into(), "cycle_b".into())]),
    );
    metadata.module_reexports.insert(
        "cycle_b".into(),
        List::from_iter([("x".into(), "x".into(), "cycle_a".into())]),
    );
    let modules = project(&metadata, None);
    let alias = module(&modules, "hop39")
        .exports
        .get(&"alias39".into())
        .unwrap();
    assert_eq!(alias.original_name.as_deref(), Some("answer"));
    assert_eq!(alias.source_module, module(&modules, "origin").id);
    assert!(module(&modules, "cycle_a").exports.is_empty());
}

#[test]
fn scope_follows_explicit_dependencies_without_admitting_unrelated_descendants() {
    let mut metadata = CoreMetadata::default();
    metadata
        .functions
        .insert("answer".into(), function("answer", "source", None, true));
    metadata.functions.insert(
        "secret".into(),
        function("secret", "facade.unrelated", None, true),
    );
    metadata.module_reexports.insert(
        "facade".into(),
        List::from_iter([("answer".into(), "answer".into(), "source".into())]),
    );
    let scope = Set::from_iter([Text::from("facade")]);
    let modules = project(&metadata, Some(&scope));
    assert!(
        module(&modules, "facade")
            .exports
            .get(&"answer".into())
            .is_some()
    );
    assert_eq!(modules.len(), 2);
    let other = project(&metadata, None);
    assert_eq!(
        other.len(),
        3,
        "a scoped projection cannot poison later complete results"
    );
}

#[test]
fn ambiguous_reexports_refuse_instead_of_choosing_a_same_spelled_declaration() {
    let mut metadata = CoreMetadata::default();
    for owner in ["a", "b"] {
        metadata.functions.insert(
            format!("{owner}.answer").into(),
            function("answer", owner, None, true),
        );
    }
    metadata.module_reexports.insert(
        "facade".into(),
        List::from_iter([
            ("answer".into(), "answer".into(), "a".into()),
            ("answer".into(), "answer".into(), "b".into()),
        ]),
    );
    let mut id = 0;
    assert!(
        project_modules(&metadata, None, |_| {
            id += 1;
            ModuleId::new(id)
        })
        .is_err()
    );
}

#[test]
fn short_archive_variant_and_mounted_owner_share_ordered_parameters() {
    use std::sync::Arc;
    use verum_ast::FileId;
    use verum_fast_parser::VerumParser;
    use verum_modules::ModuleRegistry;
    use verum_types::{Type, TypeChecker};

    let owner = "core.demo.bounds";
    let key = "core.demo.bounds.Packet";
    let mut packet = ty("Packet", "core.demo", Some(owner), true);
    packet.generic_params = ["Unused", "Payload"]
        .into_iter()
        .enumerate()
        .map(|(index, name)| GenericParam {
            name: name.into(),
            bounds: List::new(),
            default: None,
            type_bounds: List::new(),
            pid: Some(index as u16),
        })
        .collect();
    packet.kind = TypeDescriptorKind::Variant {
        cases: [
            VariantCase {
                name: "Reply".into(),
                payload: Some(VariantPayload::Tuple(List::from_single("Payload".into()))),
            },
            VariantCase {
                name: "Empty".into(),
                payload: None,
            },
        ]
        .into_iter()
        .collect(),
    };
    let mut metadata = CoreMetadata::default();
    metadata.type_declaration_order.push("Packet".into());
    metadata.types.insert(key.into(), packet.clone());
    let mut foreign = packet.clone();
    foreign.origin_module_path = Some("core.demo.foreign".into());
    metadata
        .types
        .insert("core.demo.foreign.Packet".into(), foreign);
    metadata.types.insert("Packet".into(), packet);
    let metadata = Arc::new(metadata);

    for eager in [false, true] {
        for (case, source, accepts) in [
            (
                "valid",
                r#"mount core.demo.bounds.Packet; fn ok() -> Packet<Int, Text> { Packet.Reply("ok") }"#,
                true,
            ),
            (
                "glob",
                r#"mount core.demo.bounds.*; fn ok() -> Packet<Int, Text> { Packet.Reply("ok") }"#,
                true,
            ),
            (
                "glob-payload",
                "mount core.demo.bounds.*; fn wrong() -> Packet<Int, Text> { Packet.Reply(15) }",
                false,
            ),
            (
                "renamed",
                r#"mount core.demo.bounds.{Packet as Answer}; fn ok() -> Answer<Int, Text> { Answer.Reply("ok") }"#,
                true,
            ),
            (
                "renamed-payload",
                "mount core.demo.bounds.Packet as Answer; fn wrong() -> Answer<Int, Text> { Answer.Reply(15) }",
                false,
            ),
            (
                "renamed-foreign",
                r#"mount core.demo.foreign.Packet as Answer; fn wrong() -> core.demo.bounds.Packet<Int, Text> { Answer.Reply("ok") }"#,
                false,
            ),
            (
                "payload",
                "mount core.demo.bounds.Packet; fn wrong() -> Packet<Int, Text> { Packet.Reply(15) }",
                false,
            ),
            (
                "arity",
                r#"mount core.demo.bounds.Packet; fn extra() -> Packet<Int, Text, Bool> { Packet.Reply("ok") }"#,
                false,
            ),
            (
                "renamed",
                r#"mount core.demo.bounds.{Packet as Answer}; fn ok(p: Answer<Int, Text>) -> Answer<Int, Text> { p }"#,
                true,
            ),
            (
                "qualified",
                r#"fn ok() -> core.demo.bounds.Packet<Int, Text> { core.demo.bounds.Packet.Reply("ok") }"#,
                true,
            ),
            (
                "qualified-payload",
                "fn wrong() -> core.demo.bounds.Packet<Int, Text> { core.demo.bounds.Packet.Reply(15) }",
                false,
            ),
            (
                "foreign-owner",
                r#"fn wrong() -> core.demo.bounds.Packet<Int, Text> { core.demo.foreign.Packet.Reply("ok") }"#,
                false,
            ),
            (
                "missing-owner",
                r#"fn wrong() -> core.demo.bounds.Packet<Int, Text> { core.demo.missing.Packet.Reply("ok") }"#,
                false,
            ),
            (
                "distinct-owners",
                r#"fn ok() -> core.demo.bounds.Packet<Int, Text> {
                    let other: core.demo.foreign.Packet<Text, Int> = core.demo.foreign.Packet.Reply(42);
                    core.demo.bounds.Packet.Reply("ok")
                }"#,
                true,
            ),
        ] {
            let ast = VerumParser::new()
                .parse_module_str(source, FileId::new(1))
                .unwrap();
            let mut registry = ModuleRegistry::new();
            for projected in project(&metadata, None) {
                registry.register(projected);
            }
            let mut checker = if eager {
                TypeChecker::new_with_core_eager(metadata.clone())
            } else {
                TypeChecker::new_with_core(metadata.clone())
            };
            checker.set_current_module_path("outside");
            checker.set_module_registry_direct(registry);
            checker.register_builtins();
            checker.register_stdlib_types_for_module(&ast);
            let mut body_errors = List::new();
            let mut issues = checker.with_prepared_module(&ast, |checker| {
                body_errors = checker.check_prepared_module_bodies(&ast);
            });
            issues.extend(body_errors);
            issues.extend(checker.take_deferred_errors());
            let errors: List<_> = issues.iter().chain(checker.diagnostic_sources()).collect();
            assert_eq!(
                errors.is_empty(),
                accepts,
                "{case} eager={eager}: {errors:?}"
            );
            let Some(Type::Record(slots)) = checker.resolved_type(&format!("__type_params_{key}"))
            else {
                panic!("missing declaration parameters for {case}, eager={eager}");
            };
            assert_eq!(
                slots
                    .keys()
                    .map(Text::as_str)
                    .collect::<List<_>>()
                    .as_slice(),
                ["Unused", "Payload"]
            );
            let Some(Type::Variant(cases)) = checker.resolved_type(key) else {
                panic!("missing declaration template for {case}, eager={eager}");
            };
            assert_eq!(
                cases.get(&Text::from("Reply")),
                slots.get(&Text::from("Payload")),
                "{case} eager={eager}"
            );
            assert_eq!(
                checker.resolved_type(&format!("__type_var_order_{key}")),
                Some(&Type::Tuple(slots.values().cloned().collect())),
                "{case} eager={eager}"
            );
            if source.starts_with("mount") {
                assert_eq!(
                    checker.resolved_type("__type_params_Packet"),
                    checker.resolved_type(&format!("__type_params_{key}"))
                );
            }
            if !accepts {
                assert!(
                    !errors.iter().any(|error| {
                        let msg = error.to_diagnostic();
                        msg.message().contains("missing declaration-owned")
                            || msg.message().contains("not a function")
                    }),
                    "{case}: {errors:?}"
                );
            }
        }
    }
}
