//! Explicit source slots select carried IDs, including non-type holes and legacy absence.
use std::sync::Arc;
use verum_common::{List, Set, Text};
use verum_fast_parser::Parser;
use verum_types::{TypeChecker, core_metadata::*};

fn descriptor(owner: &str, id: u16, slots: Option<List<Option<u16>>>) -> FunctionDescriptor {
    FunctionDescriptor {
        source_signature: None,
        name: "choose".into(),
        module_path: owner.into(),
        origin_module_path: None,
        generic_params: List::from_iter([GenericParam {
            name: "T".into(),
            bounds: List::new(),
            default: None,
            type_bounds: List::new(),
            pid: Some(id),
        }]),
        params: List::from_iter([ParamDescriptor {
            name: "value".into(),
            ty: format!("__generic_{id}").into(),
            declared_ty: "T".into(),
            has_default: false,
            default_literal: None,
        }]),
        return_type: format!("__generic_{id}").into(),
        contexts: List::new(),
        is_async: false,
        is_unsafe: false,
        intrinsic_id: None,
        parent_type: None,
        impl_generic_names: List::new(),
        is_const: false,
        decl_span: None,
        is_public: true,
        explicit_type_param_ids: slots,
    }
}
fn typed_value_descriptor(owner: &str) -> FunctionDescriptor {
    let source = Parser::new("public fn choose<Shape: meta [Int; 3], T>(value: T) -> T { value }")
        .parse_module()
        .unwrap();
    let verum_ast::ItemKind::Function(function) = &source.items[0].kind else {
        panic!("function declaration")
    };
    let mut fd = descriptor(owner, 7, None);
    fd.source_signature = verum_ast::source_signature::source_signature(function, false).unwrap().map(Into::into);
    fd
}

fn errors(metadata: CoreMetadata, source: &str, eager: bool) -> List<Text> {
    errors_with_source(metadata, source, eager, None)
}
fn errors_with_source(
    metadata: CoreMetadata,
    source: &str,
    eager: bool,
    provider: Option<(&str, &str)>,
) -> List<Text> {
    errors_in("consumer", metadata, source, eager, provider)
}

fn errors_in(
    consumer: &str,
    metadata: CoreMetadata,
    source: &str,
    eager: bool,
    provider: Option<(&str, &str)>,
) -> List<Text> {
    let metadata: CoreMetadata =
        serde_json::from_slice(&serde_json::to_vec(&metadata).unwrap()).unwrap();
    // Archive imports supply module identities independently of source ASTs.
    // Empty declarations deliberately force the checker to use the metadata.
    let mut registry = verum_modules::ModuleRegistry::new();
    let owners: Set<Text> = metadata
        .functions
        .values()
        .flat_map(|fd| {
            [
                fd.module_path.clone(),
                fd.origin_module_path
                    .clone()
                    .unwrap_or_else(|| fd.module_path.clone()),
            ]
        })
        .collect();
    for (index, owner) in owners.iter().enumerate() {
        let body = provider
            .filter(|(selected, _)| *selected == owner.as_str())
            .map_or("", |(_, source)| source);
        let id = verum_modules::ModuleId::new(index as u32);
        let path = verum_modules::ModulePath::from_str(owner);
        let ast = Parser::new(body).parse_module().unwrap();
        let exports = verum_modules::extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = verum_modules::ModuleInfo::new(
            id,
            path,
            ast,
            verum_ast::FileId::new(index as u32),
            body.into(),
        );
        info.exports = exports;
        registry.register(info);
    }
    let checker = if eager {
        TypeChecker::new_with_core_eager(Arc::new(metadata))
    } else {
        TypeChecker::new_with_core(Arc::new(metadata))
    };
    errors_with_registry(checker, registry, consumer, source)
}

fn errors_with_registry(
    mut checker: TypeChecker,
    registry: verum_modules::ModuleRegistry,
    consumer: &str,
    source: &str,
) -> List<Text> {
    checker.register_primitives();
    checker.set_current_module_path(consumer);
    checker.set_module_registry_direct(registry);
    let ast = Parser::new(source).parse_module().expect("source grammar");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors: List<Text> = ast
        .items
        .iter()
        .filter_map(|item| {
            checker
                .check_item(item)
                .err()
                .map(|e| format!("{e:?}").into())
        })
        .collect();
    errors.extend(
        checker
            .take_deferred_errors()
            .into_iter()
            .map(|e| format!("{e:?}").into()),
    );
    errors.extend(
        checker
            .diagnostic_sources()
            .iter()
            .map(|e| format!("{e:?}").into()),
    );
    errors
}
fn metadata(id: u16, slots: Option<List<Option<u16>>>) -> CoreMetadata {
    let mut metadata = CoreMetadata::default();
    metadata.functions.insert(
        "core.alpha.choose".into(),
        descriptor("core.alpha", id, slots),
    );
    metadata
}
#[test]
fn imported_type_slots_bind_their_exact_carried_id() {
    for eager in [false, true] {
        for id in [0, 7, 0x8000] {
            let metadata = metadata(id, Some(List::from_iter([Some(id)])));
            let good = "fn probe()->Bool { core.alpha.choose<Bool>(true) }";
            assert!(
                errors(metadata.clone(), good, eager).is_empty(),
                "id={id} eager={eager}: {:?}",
                errors(metadata.clone(), good, eager)
            );
            let valid_array = "fn probe()->[Byte; 3] { core.alpha.choose<[Byte; 3]>([1 as Byte, 2 as Byte, 3 as Byte]) }";
            assert!(
                errors(metadata.clone(), valid_array, eager).is_empty(),
                "{valid_array}: {:?}",
                errors(metadata.clone(), valid_array, eager)
            );
            let bad = "fn probe()->Bool { core.alpha.choose<[Byte; 3]>(true) }";
            assert!(
                !errors(metadata, bad, eager).is_empty(),
                "array type must constrain imported value, id={id}"
            );
        }
    }
}
#[test]
fn absent_or_invalid_roster_does_not_guess_bracket_role() {
    for slots in [None, Some(List::from_iter([Some(9)]))] {
        let metadata = metadata(7, slots);
        let source = "fn probe()->Bool { core.alpha.choose<[Byte; 3]>(true) }";
        let errors = errors(metadata, source, false);
        assert!(
            errors
                .iter()
                .any(|e| e.contains("declaration-owned slot metadata")),
            "{errors:?}"
        );
    }
}
#[test]
fn missing_json_field_remains_unknown() {
    let fd = descriptor("core.alpha", 7, Some(List::from_iter([Some(7)])));
    let mut json = serde_json::to_value(fd).unwrap();
    json.as_object_mut()
        .unwrap()
        .remove("explicit_type_param_ids");
    let fd: FunctionDescriptor = serde_json::from_value(json).unwrap();
    assert!(fd.explicit_type_param_ids.is_none());
}

#[test]
fn sibling_and_renamed_imports_keep_their_own_slot_rosters() {
    for eager in [false, true] {
        for reverse in [false, true] {
            let alpha = typed_value_descriptor("core.alpha");
            let beta = descriptor("core.beta", 0x8000, Some(List::from_iter([Some(0x8000)])));
            let mut metadata = CoreMetadata::default();
            let entries = if reverse {
                [("core.beta.choose", beta), ("core.alpha.choose", alpha)]
            } else {
                [("core.alpha.choose", alpha), ("core.beta.choose", beta)]
            };
            for (key, fd) in entries {
                metadata.functions.insert(key.into(), fd);
            }
            for (prefix, call) in [
                ("", "core.alpha.choose<[2; 3], [Byte; 3]>(true)"),
                (
                    "mount core.alpha.{choose};",
                    "choose<[2; 3], [Byte; 3]>(true)",
                ),
                (
                    "mount core.alpha.{choose as selected};",
                    "selected<[2; 3], [Byte; 3]>(true)",
                ),
                ("", "core.beta.choose<[Byte; 3]>(true)"),
            ] {
                let bad = format!("{prefix} fn probe()->Bool {{ {call} }}");
                let good = bad.replace("[Byte; 3]", "Bool");
                assert!(
                    errors(metadata.clone(), &good, eager).is_empty(),
                    "{good}: {:?}",
                    errors(metadata.clone(), &good, eager)
                );
                assert!(
                    !errors(metadata.clone(), &bad, eager).is_empty(),
                    "wrong array value accepted: {bad}"
                );
            }
        }
    }
}

#[test]
fn duplicate_carried_ids_do_not_prove_slot_identity() {
    let mut metadata = metadata(7, Some(List::from_iter([Some(7)])));
    let fd = metadata
        .functions
        .get_mut(&Text::from("core.alpha.choose"))
        .unwrap();
    fd.generic_params.push(GenericParam {
        name: "U".into(),
        bounds: List::new(),
        default: None,
        type_bounds: List::new(),
        pid: Some(7),
    });
    let problems = errors(
        metadata,
        "fn probe()->Bool {core.alpha.choose<[Byte; 3]>(true)}",
        false,
    );
    assert!(
        problems
            .iter()
            .any(|e| e.contains("declaration-owned slot metadata")),
        "{problems:?}"
    );
}

#[test]
fn packed_callable_metadata_retains_the_declaring_file() {
    let mut metadata = CoreMetadata::default();
    let mut fd = descriptor("core", 7, Some(List::from_iter([Some(7)])));
    fd.origin_module_path = Some("core.alpha".into());
    metadata.functions.insert("core.choose".into(), fd);
    for eager in [false, true] {
        let good = errors(
            metadata.clone(),
            "fn probe()->Bool {core.alpha.choose<Bool>(true)}",
            eager,
        );
        assert!(good.is_empty(), "{good:?}");
        let bad = errors(
            metadata.clone(),
            "fn probe()->Bool {core.alpha.choose<Bool>(73)}",
            eager,
        );
        assert!(
            !bad.is_empty(),
            "explicit declared type cannot be inferred away"
        );
    }
}

#[test]
fn archived_callable_keys_do_not_override_owner_visibility_or_source() {
    let call = "fn probe()->Bool {core.alpha.choose<Bool>(true)}";
    let baseline = metadata(7, Some(List::from_iter([Some(7)])));
    for body in [
        "fn choose<T>(value: T)->T {value}",
        "public fn choose(value: Int)->Int {value}",
        "public fn other(value: Bool)->Bool {value}",
    ] {
        let errors = errors_with_source(baseline.clone(), call, false, Some(("core.alpha", body)));
        assert!(!errors.is_empty(), "stale metadata replaced source: {body}");
    }
    let mut private = baseline.clone();
    private
        .functions
        .get_mut(&Text::from("core.alpha.choose"))
        .unwrap()
        .is_public = false;
    assert!(
        !errors(private, call, false).is_empty(),
        "private archive function escaped"
    );
    let mut foreign = baseline;
    foreign
        .functions
        .get_mut(&Text::from("core.alpha.choose"))
        .unwrap()
        .origin_module_path = Some("core.beta".into());
    assert!(
        !errors(foreign, call, false).is_empty(),
        "index spelling replaced declaration ownership"
    );
}

#[test]
fn unknown_non_type_holes_refuse_explicit_arguments() {
    for eager in [false, true] {
        let metadata = metadata(7, Some(List::from_iter([None, Some(7)])));
        for source in [
            "fn probe()->Bool { core.alpha.choose<[2; 3], Bool>(true) }",
            "mount core.alpha.choose as selected; fn probe()->Bool { selected<[2; 3], Bool>(true) }",
        ] {
            let errors = errors(metadata.clone(), source, eager);
            assert!(
                errors.iter().any(|error| error.contains("E405")
                    && error.contains("declaration-owned parameter kind")),
                "{source}: {errors:?}"
            );
        }
    }
}

#[test]
fn declared_value_array_slot_checks_its_carrier_and_extent() {
    let mut metadata = CoreMetadata::default();
    metadata.functions.insert(
        "core.alpha.choose".into(),
        typed_value_descriptor("core.alpha"),
    );
    for eager in [false, true] {
        let good = errors(
            metadata.clone(),
            "fn probe()->[Byte; 3] {core.alpha.choose<[2; 3], [Byte; 3]>([1 as Byte, 2 as Byte, 3 as Byte])}",
            eager,
        );
        assert!(good.is_empty(), "{good:?}");
        for value in ["[true; 3]", "[2; 4]"] {
            let source = format!("fn probe()->Bool {{core.alpha.choose<{value}, Bool>(true)}}");
            let rejected = errors(metadata.clone(), &source, eager);
            assert!(
                !rejected.is_empty(),
                "array value does not inhabit its declared carrier: {source}"
            );
        }
    }
}

// A lazy archive registers the root before the individual source files.
// Registering every origin unconditionally would mask the namespace-call path.
fn errors_with_root_only(
    index: &Arc<verum_types::CoreMetadataIndex>,
    caller: &str,
    source: &str,
) -> List<Text> {
    let mut registry = verum_modules::ModuleRegistry::new();
    registry.register(verum_modules::ModuleInfo::new(
        verum_modules::ModuleId::new(0),
        verum_modules::ModulePath::from_str("core"),
        Parser::new("").parse_module().unwrap(),
        verum_ast::FileId::new(0),
        "".into(),
    ));
    errors_with_registry(TypeChecker::new_with_core_index(index.clone()), registry, caller, source)
}

fn check_rounding_owners(index: &Arc<verum_types::CoreMetadataIndex>) {
    assert!(index.is_sharded());
    for (binding, local) in [
        ("RoundingMode", "RoundingMode"),
        ("RoundingMode as MatrixMode", "MatrixMode"),
    ] {
        let imports = format!(
            "mount core.math.advanced.{{{binding}}};
             mount core.text.numeric.decimal.{{RoundingMode as DecimalMode}};"
        );
        let ok = format!(
            "{imports}
             fn decimal() -> DecimalMode {{ DecimalMode.HalfEven }}
             fn matrix() -> {local} {{ {local}.RoundNearest }}
             fn explicit() -> {local} {{ core.math.advanced.RoundingMode.RoundDown }}"
        );
        let errors = errors_with_root_only(index, "consumer", &ok);
        assert!(errors.is_empty(), "{ok}: {errors:?}");
        for (owner, case) in [
            (local, "HalfEven"),
            ("core.math.advanced.RoundingMode", "HalfEven"),
            ("core.math.advanced.RoundingMode", "MissingMode"),
        ] {
            let source = format!("{imports} fn probe() -> {local} {{ {owner}.{case} }}");
            let errors = errors_with_root_only(index, "consumer", &source);
            assert!(
                errors.iter().any(|error| error.contains("UnknownVariantConstructor")
                    && error.contains(case)
                    && error.contains("RoundNearest")),
                "{source}: {errors:?}"
            );
        }
    }
}

#[test]
fn archived_monomorphic_sums_own_their_cases_across_mounts_and_renames() {
    use verum_types::{CoreMetadataIndex, core_metadata_index::encode_metadata_v2};

    // Use the actual wire format even when no release artifacts are installed.
    // The decimal declaration wins the short slot, as in the full archive.
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    for (bundle, owner, tags) in [
        ("core.math", "core.math.advanced", ["RoundNearest", "RoundDown"]),
        ("core.text.numeric", "core.text.numeric.decimal", ["HalfEven", "HalfUp"]),
    ] {
        let descriptor = TypeDescriptor {
            source_declaration: None,
            name: "RoundingMode".into(),
            module_path: bundle.into(),
            origin_module_path: Some(owner.into()),
            generic_params: List::new(),
            kind: TypeDescriptorKind::Variant {
                cases: tags.into_iter().map(|name| VariantCase {
                    name: name.into(),
                    payload: None,
                }).collect(),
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
        let key: Text = format!("{owner}.RoundingMode").into();
        metadata.type_declaration_order.push(key.clone());
        metadata.types.insert(key.clone(), descriptor.clone());
        metadata.types.insert("RoundingMode".into(), descriptor);
        metadata.declaration_type_bindings.entry(owner.into()).or_default()
            .insert("RoundingMode".into(), Some(key));
    }
    let verify = |bytes: &[u8]| {
        let index = CoreMetadataIndex::open_owned(Arc::from(bytes)).unwrap();
        check_rounding_owners(&Arc::new(index));
    };
    verify(&encode_metadata_v2(&metadata).unwrap());
    if let Some(path) = std::env::var_os("VERUM_TEST_LIBRARY_METADATA") {
        verify(&std::fs::read(path).unwrap());
    }
}

#[test]
fn scoped_free_function_uses_the_declaring_file_not_the_archive_directory() {
    let declaration = Parser::new("public(in core.alpha) fn choose<T>(value: T) -> T { value }")
        .parse_module().unwrap();
    let verum_ast::ItemKind::Function(function) = &declaration.items[0].kind else {
        panic!("function declaration")
    };
    let mut descriptor = descriptor("core", 7, Some(List::from_iter([Some(7)])));
    descriptor.is_public = false;
    descriptor.origin_module_path = Some("core.alpha.ops".into());
    descriptor.source_signature =
        Some(verum_ast::source_signature::capture_source_signature(function, false).unwrap().into());
    let mut metadata = CoreMetadata::default();
    metadata.functions.insert("core.alpha.ops.choose".into(), descriptor.clone());
    metadata.functions.insert("core.choose".into(), descriptor);
    let index = Arc::new(verum_types::CoreMetadataIndex::from_metadata(Arc::new(metadata.clone())));
    for path in ["core.alpha.ops.choose", "alpha.ops.choose"] {
        let source = format!("fn probe()->Bool {{ {path}(true) }}");
        let ok = errors_with_root_only(&index, "core.alpha.sibling", &source);
        assert!(ok.is_empty(), "{source}: {ok:?}");
        for caller in ["core.alphabet", "other.alpha"] {
            let bad = errors_with_root_only(&index, caller, &source);
            assert!(bad.iter().any(|e| e.contains("UnboundVariable")), "{caller}: {source}: {bad:?}");
        }
    }
    for source in [
        "fn probe()->Bool { core.alpha.ops.choose<Bool>(37) }",
        "fn probe()->Bool { core.choose(true) }",
    ] {
        let bad = errors_with_root_only(&index, "core.alpha.sibling", source);
        assert!(!bad.is_empty(), "{source}");
    }
    let calls = [
        "mount core.alpha.ops.choose; fn probe()->Bool {choose(true)}",
        "mount core.alpha.ops.{choose as pick}; fn probe()->Bool {pick(true)}",
        "fn probe()->Bool {core.alpha.ops.choose<Bool>(true)}",
        "fn probe()->Bool {let pick = core.alpha.ops.choose; pick(true)}",
    ];
    for eager in [false, true] {
        for source in calls {
            let ok = errors_in("core.alpha.sibling", metadata.clone(), source, eager, None);
            assert!(ok.is_empty(), "{source}: {ok:?}");
            for caller in ["core.alphabet", "other.alpha", "core"] {
                let denied = errors_in(caller, metadata.clone(), source, eager, None);
                assert!(!denied.is_empty(), "{caller}: {source}");
            }
        }
        for denied in ["mount core.choose;", "mount core.alpha.ops.{choose as pick};"] {
            let provider = (denied.contains("pick")).then_some((
                "core.alpha.ops", "fn choose<T>(value: T) -> T { value }",
            ));
            let bad = errors_in("core.alpha.sibling", metadata.clone(), denied, eager, provider);
            assert!(!bad.is_empty(), "{denied}");
        }
    }
    if let Some(path) = std::env::var_os("VERUM_TEST_LIBRARY_METADATA") {
        check_published_free_calls(path);
    }
}

fn check_published_free_calls(path: std::ffi::OsString) {
    let bytes = std::fs::read(path).unwrap();
    let index = Arc::new(verum_types::CoreMetadataIndex::open_owned(Arc::from(bytes.into_boxed_slice())).unwrap());
    for caller in ["core.math.audit", "core.mathematics.audit", "other.audit"] {
        let public = "fn probe() -> Bool { core.math.ieee754.is_zero(0.0) }";
        let ok = errors_with_root_only(&index, caller, public);
        assert!(ok.is_empty(), "{caller}: {public}: {ok:?}");
        for owner in ["core.math.tensor", "math.tensor"] {
            let source = format!("fn probe() -> USize {{ {owner}.normalize_axis(-1,3) }}");
            let errors = errors_with_root_only(&index, caller, &source);
            if caller == "core.math.audit" {
                assert!(errors.is_empty(), "{caller}: {source}: {errors:?}");
            } else {
                assert!(errors.iter().any(|e| e.contains("UnboundVariable")), "{caller}: {source}: {errors:?}");
            }
        }
    }
    let wrong = "fn probe() -> USize { core.math.tensor.normalize_axis(true,3) }";
    let errors = errors_with_root_only(&index, "core.math.audit", wrong);
    assert!(!errors.is_empty() && !errors.iter().any(|e| e.contains("UnboundVariable")), "{errors:?}");
}
