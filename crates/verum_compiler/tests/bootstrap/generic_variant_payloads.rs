//! T1653: parsed source → bootstrap publication → archive wire → metadata → checker.
//! No embedded archive or hand-built type descriptor supplies the expected identity.
use super::*;
use crate::Session;
use verum_common::{List, Maybe, Shared, Text};
use verum_fast_parser::Parser;
use verum_types::{
    TypeChecker,
    core_metadata::{
        CoreMetadata, TypeDescriptorKind, VariantPayload, decode_metadata, encode_metadata,
    },
    module_projection::project_modules,
};
use verum_vbc::{
    VbcModule,
    archive::{ArchiveBuilder, VbcArchive},
    types::{TypeDescriptor, TypeId, TypeRef},
};

const COLLECTIONS: &[(&str, &str)] = &[
    (
        "core.collections.list",
        "public type List<T> is { value: T };",
    ),
    (
        "core.collections.map",
        "public type Map<K, V> is { key: K, value: V };",
    ),
    (
        "core.collections",
        "public mount .list.List; public mount .map.Map;",
    ),
];

fn parse(owner: &str, source: &str) -> verum_ast::Module {
    Parser::new(&format!("module {owner}; {source}"))
        .parse_module()
        .expect("fixture follows the source grammar")
}

fn bootstrap(prior: &[(&str, &str)], source: &str) -> (VbcModule, VbcArchive) {
    try_bootstrap(prior, source).expect("the real bootstrap producer accepts the source units")
}

fn try_bootstrap(prior: &[(&str, &str)], source: &str) -> Result<(VbcModule, VbcArchive)> {
    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(".");
    let sources: List<_> = prior
        .iter()
        .copied()
        .chain(std::iter::once(("core.encoding.json", source)))
        .map(|(owner, source)| (owner, parse(owner, source)))
        .collect();
    // compile_core registers source exports before compiling any unit. Use the
    // same export extraction and registry, including actual public re-exports.
    {
        let registry = session.module_registry();
        let mut registry = registry.write();
        for (owner, ast) in &sources {
            let id = registry.allocate_id();
            let path = ModulePath::from_str(owner);
            let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), ast.file_id, Text::new());
            info.exports = extract_exports_from_module(ast, id, &path).unwrap();
            registry.register(info);
        }
        resolve_specific_reexport_kinds(&mut registry).unwrap();
        resolve_glob_reexports(&mut registry).unwrap();
    }
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let mut builder = ArchiveBuilder::new();
    let mut produced = None;
    for (owner, ast) in &sources {
        let unit = StdlibModule {
            name: (*owner).into(),
            source_files: List::new().into(),
            dependencies: List::new().into(),
        };
        let (module, _, unavailable) = pipeline.compile_core_module_from_ast(
            &unit,
            &[(*owner, ast)],
            &config,
            &verum_ast::cfg::TargetConfig::host(),
            &[],
        )?;
        assert!(
            unavailable.is_empty(),
            "unexpected operations: {unavailable:?}"
        );
        builder.add_module(owner, &module, &[]).unwrap();
        // This is the publication performed by compile_core between units.
        pipeline
            .compiled_stdlib_modules
            .insert((*owner).into(), std::sync::Arc::new(module.clone()));
        produced = Some(module);
    }
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    Ok((produced.unwrap(), archive))
}

fn assert_unresolved(prior: &[(&str, &str)], source: &str, name: &str) {
    let error = try_bootstrap(prior, source)
        .err()
        .unwrap_or_else(|| panic!("published an unresolved {name} in {source}"));
    let message = error.to_string();
    assert!(
        message.contains("collecting declarations for core.encoding.json")
            && message.contains(&format!(
                "unresolved nominal type '{name}' in declaration scope 'core.encoding.json'"
            )),
        "unexpected refusal for {source}: {message}"
    );
}

fn json(mounts: &str, list: &str, map: &str) -> Text {
    format!("{mounts} public type JsonValue is JsonNull | JsonArray({list}<JsonValue>) | JsonObject({map}<Text, JsonValue>) | JsonCount(USize);").into()
}

fn ty<'a>(module: &'a VbcModule, owner: &str, leaf: &str) -> &'a TypeDescriptor {
    module
        .types
        .iter()
        .find(|ty| {
            ty.origin_module.and_then(|id| module.get_string(id)) == Some(owner)
                && module
                    .get_string(ty.name)
                    .is_some_and(|name| name.rsplit('.').next() == Some(leaf))
        })
        .unwrap_or_else(|| panic!("missing declared {owner}.{leaf}"))
}

fn field<'a>(module: &'a VbcModule, variant: &str) -> &'a verum_vbc::types::FieldDescriptor {
    let json = ty(module, "core.encoding.json", "JsonValue");
    let variant = json
        .variants
        .iter()
        .find(|v| module.get_string(v.name) == Some(variant))
        .unwrap();
    assert_eq!(variant.fields.len(), 1);
    &variant.fields[0]
}

fn assert_payload(module: &VbcModule, name: &str, expected: TypeRef) {
    let field = field(module, name);
    assert_eq!(field.type_ref, expected, "{name}: layout identity");
    assert_eq!(
        field.declaration_type.as_ref(),
        Some(&expected),
        "{name}: declaration identity"
    );
}

fn assert_collections(module: &VbcModule) {
    // A source record keeps its own allocation and cleanup. Resolve both IDs
    // in the consumer's pool, independently of the payloads being tested.
    let list = ty(module, "core.collections.list", "List");
    let map = ty(module, "core.collections.map", "Map");
    assert_ne!(list.id, TypeId::LIST);
    assert_ne!(map.id, TypeId::MAP);
    assert_ne!(list.id, map.id);
    assert_eq!(list.type_params.len(), 1);
    assert_eq!(map.type_params.len(), 2);
    let json = ty(module, "core.encoding.json", "JsonValue").id;
    assert_payload(
        module,
        "JsonArray",
        TypeRef::Instantiated {
            base: list.id,
            args: List::from_iter([TypeRef::Concrete(json)]).into(),
        },
    );
    assert_payload(
        module,
        "JsonObject",
        TypeRef::Instantiated {
            base: map.id,
            args: List::from_iter([TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(json)])
                .into(),
        },
    );
}

fn metadata(archive: &VbcArchive) -> CoreMetadata {
    let metadata =
        crate::archive_metadata::archive_to_core_metadata(archive).expect("valid archive metadata");
    decode_metadata(&encode_metadata(&metadata).unwrap()).unwrap()
}

fn payload(metadata: &CoreMetadata, name: &str) -> List<Text> {
    let desc = metadata
        .types
        .get(&Text::from("core.encoding.json.JsonValue"))
        .unwrap();
    let TypeDescriptorKind::Variant { cases } = &desc.kind else {
        panic!("variant descriptor")
    };
    let case = cases.iter().find(|case| case.name == name).unwrap();
    let Maybe::Some(VariantPayload::Tuple(types)) = &case.payload else {
        panic!("tuple payload")
    };
    types.clone()
}

fn errors(archive: &VbcArchive, source: &str, eager: bool) -> List<Text> {
    let metadata = metadata(archive);
    let mut registry = verum_modules::ModuleRegistry::new();
    // Reconstruct visibility and constructor exports from the wire only.
    for info in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
        registry.register(info);
    }
    let metadata = Shared::new(metadata).into_arc();
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_module_registry_direct(registry);
    checker.set_current_module_path("consumer");
    if eager {
        checker.load_core_eager(metadata);
    } else {
        checker.register_primitives();
        checker.set_core_metadata(metadata);
    }
    let ast = Parser::new(source)
        .parse_module()
        .expect("consumer grammar");
    checker.register_stdlib_types_for_module(&ast);
    let mut errors = List::new();
    let preparation = checker.with_prepared_module(&ast, |checker| {
        errors.extend(checker.check_prepared_module_bodies(&ast));
    });
    assert!(
        preparation.is_empty(),
        "consumer declarations must resolve even for bad calls, eager={eager}: {source}: {preparation:?}"
    );
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| {
            assert!(
                matches!(error, verum_types::TypeError::Mismatch { .. }),
                "unexpected error eager={eager}: {source}: {error:?}"
            );
            Text::from(error.to_string())
        })
        .collect()
}

#[test]
fn declared_generic_variant_exact_owners_survive_bootstrap_and_wire() {
    let source = json(
        "mount core.collections.list.List; mount core.collections.map.Map;",
        "List",
        "Map",
    );
    let (module, archive) = bootstrap(COLLECTIONS, &source);
    assert_collections(&module);
    assert_collections(&archive.load_module("core.encoding.json").unwrap());
}

#[test]
fn declared_generic_variant_umbrella_and_short_mounts_survive_bootstrap_and_wire() {
    for mount in ["core.collections", "collections"] {
        let source = json(&format!("mount {mount}.{{List, Map}};"), "List", "Map");
        let (module, archive) = bootstrap(COLLECTIONS, &source);
        assert_collections(&module);
        assert_collections(&archive.load_module("core.encoding.json").unwrap());
        let metadata = metadata(&archive);
        assert_eq!(
            payload(&metadata, "JsonArray").as_slice(),
            &["List<JsonValue>"]
        );
        assert_eq!(
            payload(&metadata, "JsonObject").as_slice(),
            &["Map<Text, JsonValue>"]
        );
    }
}

#[test]
fn declared_generic_variant_mount_aliases_keep_declared_identity() {
    let source = json(
        "mount collections.{List as Sequence, Map as Dictionary};",
        "Sequence",
        "Dictionary",
    );
    let (module, archive) = bootstrap(COLLECTIONS, &source);
    assert_collections(&module);
    assert_collections(&archive.load_module("core.encoding.json").unwrap());
}

#[test]
fn declared_generic_variant_foreign_same_leaf_is_not_a_builtin() {
    let mut prior: List<_> = COLLECTIONS.iter().copied().collect();
    prior.extend([(
        "foreign.collections",
        "public type List<T> is { item: T }; public type Map<K,V> is { left: K, right: V };",
    )]);
    let source = json("mount foreign.collections.{List, Map};", "List", "Map");
    let (module, archive) = bootstrap(&prior, &source);
    let declared = archive.load_module("foreign.collections").unwrap();
    assert_ne!(
        ty(&declared, "foreign.collections", "List").id,
        TypeId::LIST
    );
    assert_ne!(ty(&declared, "foreign.collections", "Map").id, TypeId::MAP);
    for module in [&module, &archive.load_module("core.encoding.json").unwrap()] {
        let list = ty(module, "foreign.collections", "List").id;
        let map = ty(module, "foreign.collections", "Map").id;
        assert_ne!(
            list,
            TypeId::LIST,
            "foreign declaration cannot claim the canonical carrier"
        );
        assert_ne!(
            map,
            TypeId::MAP,
            "foreign declaration cannot claim the canonical carrier"
        );
        let json = ty(module, "core.encoding.json", "JsonValue").id;
        assert_payload(
            module,
            "JsonArray",
            TypeRef::Instantiated {
                base: list,
                args: List::from_iter([TypeRef::Concrete(json)]).into(),
            },
        );
        assert_payload(
            module,
            "JsonObject",
            TypeRef::Instantiated {
                base: map,
                args: List::from_iter([TypeRef::Concrete(TypeId::TEXT), TypeRef::Concrete(json)])
                    .into(),
            },
        );
    }
}

#[test]
fn declared_generic_variant_local_shadow_and_missing_owner_never_select_a_stranger() {
    let source = json(
        "mount collections.{List, Map}; type List<T> is { local: T };",
        "List",
        "Map",
    );
    let (module, archive) = bootstrap(COLLECTIONS, &source);
    for module in [&module, &archive.load_module("core.encoding.json").unwrap()] {
        let local = ty(module, "core.encoding.json", "List").id;
        assert_ne!(local, TypeId::LIST);
        let json_id = ty(module, "core.encoding.json", "JsonValue").id;
        assert_payload(
            module,
            "JsonArray",
            TypeRef::Instantiated {
                base: local,
                args: List::from_iter([TypeRef::Concrete(json_id)]).into(),
            },
        );
    }
    // Isolate each missing import so the first rejection cannot mask the other.
    for (missing, present) in [("List", "Map"), ("Map", "List")] {
        let mounts = format!("mount absent.collections.{missing}; mount collections.{present};");
        assert_unresolved(COLLECTIONS, &json(&mounts, "List", "Map"), missing);
    }
}

fn checker_contract(mounts: &str) {
    let source = json(mounts, "List", "Map");
    let (_, archive) = bootstrap(COLLECTIONS, &source);
    for eager in [false, true] {
        for (variant, value_type, wrong_types) in [
            ("JsonArray", "List<JsonValue>", &["Bool", "List<Bool>"][..]),
            (
                "JsonObject",
                "Map<Text, JsonValue>",
                &["Bool", "Map<Bool, JsonValue>", "Map<Text, Bool>"][..],
            ),
        ] {
            let source = format!(
                "mount core.collections.list.List; mount core.collections.map.Map; \
                 mount core.encoding.json.{{JsonValue, {variant}}}; \
                 fn wrap(value: {value_type})->JsonValue {{ {variant}(value) }}"
            );
            // Keep the consumer spelling identical for direct and umbrella
            // producer mounts. T1212's checker authority resolves the nominal
            // owner; the fixture does not rewrite Map to a qualified alias.
            let good = errors(&archive, &source, eager);
            assert!(good.is_empty(), "{variant} eager={eager}: {good:?}");
            for wrong_type in wrong_types {
                let wrong = source.replace(value_type, wrong_type);
                assert!(
                    !errors(&archive, &wrong, eager).is_empty(),
                    "wrong payload accepted eager={eager}: {wrong}"
                );
            }
        }
    }
}

#[test]
fn declared_generic_variant_genuine_usize_payload_remains_usize() {
    let mut prior: List<_> = COLLECTIONS.iter().copied().collect();
    prior.push((
        "core.base.primitives",
        "public type ScalarMarker is protocol {}; implement ScalarMarker for USize {}",
    ));
    let source = json("mount collections.{List, Map};", "List", "Map");
    let (module, archive) = bootstrap(&prior, &source);
    let decoded = archive.load_module("core.encoding.json").unwrap();
    // USize shares the pointer-width ABI carrier. Its semantic declaration
    // uses the unsigned integer identity, and its source spelling survives.
    for module in [&module, &decoded] {
        let count = field(module, "JsonCount");
        assert_eq!(count.type_ref, TypeRef::Concrete(TypeId::USIZE));
        assert_eq!(count.declaration_type, Some(TypeRef::Concrete(TypeId::U64)));
        assert_eq!(module.get_string(count.type_name), Some("USize"));
    }
    // Ordinary sums publish their cases directly. The optional source AST
    // is reserved for semantics that cannot be carried by the descriptor.
    let types = payload(&metadata(&archive), "JsonCount");
    assert_eq!(types.as_slice(), &["UInt64"]);
    assert_eq!(
        TypeId::from_well_known_scalar_name(&types[0]),
        Some(TypeId::U64)
    );
}

#[test]
fn declared_generic_variant_direct_metadata_drives_checker_acceptance_and_refusal() {
    checker_contract("mount core.collections.list.List; mount core.collections.map.Map;");
}

#[test]
fn declared_generic_variant_umbrella_metadata_drives_checker_acceptance_and_refusal() {
    checker_contract("mount collections.{List, Map};");
}

#[test]
fn declared_generic_variant_broken_or_private_reexport_never_borrows_parent_identity() {
    let source = json(
        "mount broken.exports.List; mount collections.Map;",
        "List",
        "Map",
    );
    let mut broken: List<_> = COLLECTIONS.iter().copied().collect();
    broken.extend([
        ("broken", "public type List<T> is { parent: T };"),
        ("broken.exports", "public mount broken.missing.List;"),
    ]);
    assert_unresolved(&broken, &source, "List");

    // Visibility is checked in the exporting module before JsonValue can
    // reference the declaration. Reject the specific private target there.
    let mut private: List<_> = COLLECTIONS.iter().copied().collect();
    private.extend([
        ("broken", "type List<T> is { hidden: T };"),
        ("broken.exports", "public mount broken.List;"),
    ]);
    let error = try_bootstrap(&private, &source)
        .err()
        .expect("a private declaration cannot be re-exported");
    let message = error.to_string();
    assert!(
        message.contains("compiling stdlib bodies for broken.exports")
            && message.contains("invalid source mount: type mount `broken.List` is inaccessible from `broken.exports`"),
        "unexpected private re-export refusal: {message}"
    );
}

#[test]
fn declared_generic_variant_renamed_reexport_chains_preserve_identity() {
    let mut prior: List<_> = COLLECTIONS.iter().copied().collect();
    prior.extend([
        (
            "facade",
            "public mount core.collections.{List as Sequence, Map as Dictionary};",
        ),
        (
            "facade.outer",
            "public mount facade.{Sequence as Items, Dictionary as Table};",
        ),
    ]);
    let source = json("mount facade.outer.{Items, Table};", "Items", "Table");
    let (module, archive) = bootstrap(&prior, &source);
    assert_collections(&module);
    assert_collections(&archive.load_module("core.encoding.json").unwrap());
}

#[test]
fn declared_generic_variant_nonbuiltin_export_uses_the_same_source_authority() {
    let (module, archive) = bootstrap(
        &[
            ("alpha", "public type Widget<T> is { item: T };"),
            ("facade", "public mount alpha.{Widget as Wrapper};"),
        ],
        "mount facade.Wrapper; public type JsonValue is JsonArray(Wrapper<Int>);",
    );
    for module in [&module, &archive.load_module("core.encoding.json").unwrap()] {
        let widget = ty(module, "alpha", "Widget").id;
        assert_payload(
            module,
            "JsonArray",
            TypeRef::Instantiated {
                base: widget,
                args: List::from_iter([TypeRef::Concrete(TypeId::INT)]).into(),
            },
        );
    }
}

#[test]
fn declared_generic_variant_exact_cog_dependency_retains_its_descriptor() {
    let (module, archive) = bootstrap(
        &[("core.alpha", "public(cog) type Internal is { value: Int };")],
        "public type JsonValue is JsonArray(core.alpha.Internal);",
    );
    // This exact declaration is already in the bootstrap catalog, while the
    // public-export-only resolver deliberately declines restricted exports.
    // Keep the producer dependency; this does not bypass checker visibility.
    for module in [&module, &archive.load_module("core.encoding.json").unwrap()] {
        let internal = ty(module, "core.alpha", "Internal");
        assert_payload(module, "JsonArray", TypeRef::Concrete(internal.id));
    }
}

#[test]
fn declared_generic_variant_map_head_with_primitive_arguments_checks() {
    let (_, archive) = bootstrap(
        COLLECTIONS,
        "mount collections.Map; public type JsonValue is JsonObject(Map<Text, Int>);",
    );
    for eager in [false, true] {
        let source = "mount core.collections.map.Map; mount core.encoding.json.{JsonValue, JsonObject}; fn wrap(value: Map<Text, Int>)->JsonValue { JsonObject(value) }";
        let diagnostics = errors(&archive, source, eager);
        assert!(
            diagnostics.is_empty(),
            "primitive Map eager={eager}: {diagnostics:?}"
        );
    }
}

#[test]
fn declared_generic_variant_recursive_argument_without_container_checks() {
    let (_, archive) = bootstrap(
        &[],
        "public type JsonValue is JsonNull | JsonSelf(JsonValue);",
    );
    for eager in [false, true] {
        let source = "mount core.encoding.json.{JsonValue, JsonSelf}; fn wrap(value: JsonValue)->JsonValue { JsonSelf(value) }";
        let diagnostics = errors(&archive, source, eager);
        assert!(
            diagnostics.is_empty(),
            "recursive value eager={eager}: {diagnostics:?}"
        );
    }
}

#[test]
fn declared_generic_variant_nonbuiltin_head_with_primitive_argument_checks() {
    let (_, archive) = bootstrap(
        &[("alpha", "public type Wrapper<T> is { value: T };")],
        "mount alpha.Wrapper; public type JsonValue is JsonObject(Wrapper<Int>);",
    );
    for eager in [false, true] {
        let source = "mount core.encoding.json.{JsonValue, JsonObject}; mount alpha.Wrapper; fn wrap(value: Wrapper<Int>)->JsonValue { JsonObject(value) }";
        let diagnostics = errors(&archive, source, eager);
        assert!(
            diagnostics.is_empty(),
            "nonbuiltin head eager={eager}: {diagnostics:?}"
        );
    }
}
