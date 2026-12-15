//! Deferred refinement-name checks retain their declaring lexical authority.
use verum_ast::FileId;
use verum_common::{List, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{
    ModuleInfo, ModulePath, ModuleRegistry, SharedModuleRegistry, extract_exports_from_module,
    resolve_glob_reexports, resolve_specific_reexport_kinds,
};
use verum_types::TypeChecker;

fn errors(dependencies: &[(&str, &str)], source: &str) -> List<Text> {
    diagnostics(dependencies, source, |error| Text::from(format!("{error:?}")))
}

fn diagnostics<T>(
    dependencies: &[(&str, &str)],
    source: &str,
    project: impl Fn(&verum_types::TypeError) -> T,
) -> List<T> {
    let mut registry = ModuleRegistry::new();
    for (owner, source) in dependencies.iter().copied().chain([("consumer", source)]) {
        let id = registry.allocate_id();
        let file = FileId::new(id.as_u32());
        let ast = VerumParser::new()
            .parse_module_str(source, file)
            .expect("fixture grammar");
        let path = ModulePath::from_str(owner);
        let exports = extract_exports_from_module(&ast, id, &path).unwrap();
        let mut info = ModuleInfo::new(id, path, ast, file, source.into());
        info.exports = exports;
        registry.register(info);
    }
    resolve_glob_reexports(&mut registry).unwrap();
    resolve_specific_reexport_kinds(&mut registry).unwrap();
    let module = registry.get_by_path("consumer").unwrap().clone();
    let mut checker =
        TypeChecker::with_shared_registry(SharedModuleRegistry::from_registry(registry));
    checker.register_builtins();
    checker.set_current_module(module.id);
    checker.set_current_module_path("consumer");
    let mut errors = checker.prepare_module_declarations(&module.ast);
    for item in &module.ast.items {
        if let Err(error) = checker.check_item(item) {
            errors.push(error);
        }
    }
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(project)
        .collect()
}

const CONSUMER: &str = "mount dependency.Bounded; fn read(value: Bounded) {}";

#[test]
fn imported_refinements_resolve_private_forward_constants_in_the_declaring_file() {
    let found = errors(
        &[(
            "dependency",
            "public type Bounded is Float{it >= -LIMIT && it < LIMIT}; const LIMIT: Float = 3.141592653589793;",
        )],
        CONSUMER,
    );
    assert!(found.is_empty(), "{found:#?}");
}

#[test]
fn a_consumers_constant_cannot_supply_a_missing_dependency_name() {
    for consumer in [
        "const LIMIT: Int = 10; mount dependency.Bounded; fn read(value: Bounded) {}",
        "mount dependency.Bounded; const LIMIT: Int = 10; fn read(value: Bounded) {}",
    ] {
        let found = errors(
            &[("dependency", "public type Bounded is Int{it < LIMIT};")],
            consumer,
        );
        assert!(
            found
                .iter()
                .any(|e| e.contains("unbound variable in refinement predicate: `LIMIT`")),
            "{found:#?}"
        );
    }
}

#[test]
fn a_known_forward_name_does_not_hide_another_unknown_name() {
    let found = errors(
        &[],
        "type Bounded is Int{it > MISSING && it < LIMIT}; const LIMIT: Int = 10;",
    );
    assert!(
        found
            .iter()
            .any(|e| e.contains("unbound variable in refinement predicate: `MISSING`")),
        "{found:#?}"
    );
    assert!(
        !found
            .iter()
            .any(|e| e.contains("unbound variable in refinement predicate: `LIMIT`")),
        "{found:#?}"
    );
}

#[test]
fn private_named_mounts_and_public_reexports_retain_their_names() {
    let found = errors(
        &[
            ("limits", "public const MAX: Int = 10;"),
            ("facade", "public mount limits.{MAX as UPPER};"),
            (
                "dependency",
                "mount facade.{UPPER as LIMIT}; public type Bounded is Int{it < LIMIT};",
            ),
        ],
        CONSUMER,
    );
    assert!(found.is_empty(), "{found:#?}");
}

#[test]
fn missing_or_private_mount_targets_cannot_bind_a_predicate() {
    for declaration in ["const LIMIT: Int = 10;", "public const OTHER: Int = 10;"] {
        let found = errors(
            &[
                ("limits", declaration),
                (
                    "dependency",
                    "mount limits.LIMIT; public type Bounded is Int{it < LIMIT};",
                ),
            ],
            CONSUMER,
        );
        assert!(
            found
                .iter()
                .any(|e| e.contains("unbound variable in refinement predicate: `LIMIT`")),
            "{found:#?}"
        );
    }
}

#[test]
fn inline_refinements_keep_their_own_constants() {
    let found = errors(
        &[],
        "module nested { public type Bounded is Int{it < LIMIT}; const LIMIT: Int = 10; } mount consumer.nested.Bounded; fn read(value: Bounded) {}",
    );
    assert!(found.is_empty(), "{found:#?}");
}

mod archived {
    use super::*;
    use std::sync::Arc;
    use verum_types::core_metadata::{
        CORE_METADATA_VERSION, CoreMetadata, FunctionDescriptor, TypeDescriptor,
        TypeDescriptorKind, decode_metadata, encode_metadata,
    };

    const OWNER: &str = "bundle.bounds";
    const KEY: &str = "bundle.bounds.LIMIT";

    fn metadata() -> CoreMetadata {
        let ast = VerumParser::new()
            .parse_module_str("public type Bounded is Float{it < LIMIT};", FileId::new(1))
            .unwrap();
        let verum_ast::ItemKind::Type(declaration) = &ast.items[0].kind else {
            panic!("expected a type alias");
        };
        let mut metadata = CoreMetadata {
            version: CORE_METADATA_VERSION,
            ..CoreMetadata::default()
        };
        let ty = TypeDescriptor {
            name: declaration.name.name.clone(),
            module_path: "bundle".into(),
            origin_module_path: Some(OWNER.into()),
            source_declaration: Some(
                verum_ast::source_signature::source_type_declaration(declaration)
                    .unwrap()
                    .expect("refined alias has a semantic declaration"),
            ),
            generic_params: List::new(),
            kind: TypeDescriptorKind::Alias {
                target: "Float".into(),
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
        metadata.types.insert("bundle.bounds.Bounded".into(), ty);
        metadata.functions.insert(
            KEY.into(),
            FunctionDescriptor {
                name: KEY.into(),
                module_path: "bundle".into(),
                origin_module_path: Some(OWNER.into()),
                source_signature: None,
                generic_params: List::new(),
                params: List::new(),
                return_type: "Float".into(),
                contexts: List::new(),
                is_async: false,
                is_unsafe: false,
                intrinsic_id: None,
                parent_type: None,
                impl_generic_names: List::new(),
                is_const: true,
                decl_span: None,
                is_public: false,
                explicit_type_param_ids: None,
            },
        );
        metadata
    }

    fn check(metadata: CoreMetadata, projected: bool) -> List<Text> {
        let mut checker = TypeChecker::new_with_core(Arc::new(metadata));
        checker.set_current_module_path("consumer");
        if projected {
            let mut registry = ModuleRegistry::new();
            let id = registry.allocate_id();
            let file = FileId::new(1);
            let empty = VerumParser::new().parse_module_str("", file).unwrap();
            registry.register(ModuleInfo::new(
                id,
                ModulePath::from_str(OWNER),
                empty,
                file,
                Text::new(),
            ));
            checker.set_module_registry_direct(registry);
        }
        let client = VerumParser::new()
            .parse_module_str("const LIMIT: Float = 2.0; fn main() {}", FileId::new(2))
            .unwrap();
        checker.register_stdlib_types_for_module(&client);
        let mut errors = checker.prepare_module_declarations(&client);
        errors.extend(checker.take_deferred_errors());
        errors
            .iter()
            .chain(checker.diagnostic_sources())
            .map(|error| Text::from(format!("{error:?}")))
            .collect()
    }

    #[test]
    fn archived_alias_sees_its_own_constant_with_or_without_a_registry_projection() {
        let bytes = encode_metadata(&metadata()).unwrap();
        for projected in [false, true] {
            let errors = check(decode_metadata(&bytes).unwrap(), projected);
            assert!(errors.is_empty(), "projected={projected}: {errors:?}");
        }
    }

    #[test]
    fn an_importer_or_inexact_descriptor_cannot_supply_a_missing_refinement_constant() {
        for case in ["missing", "foreign", "renamed", "associated", "function"] {
            let mut metadata = metadata();
            let key = Text::from(KEY);
            let mut entry = metadata.functions.remove(&key).unwrap();
            match case {
                "missing" => {}
                "foreign" => entry.origin_module_path = Some("bundle.other".into()),
                "renamed" => entry.name = "OTHER".into(),
                "associated" => entry.parent_type = Some("Carrier".into()),
                "function" => entry.is_const = false,
                _ => unreachable!(),
            }
            if case != "missing" {
                metadata.functions.insert(key, entry);
            }
            let errors = check(metadata, true);
            assert!(
                errors.iter().any(
                    |error| error.contains("unbound variable in refinement predicate: `LIMIT`")
                ),
                "{case}: {errors:?}"
            );
        }
    }
}

#[test]
fn repeated_registration_reports_each_missing_identifier_at_its_source_location_once() {
    let source = "type Low is Int{it > ABSENT && it < ABSENT}; type High is Int{it < ABSENT};";
    let spans = diagnostics(&[], source, |error| match error {
        verum_types::TypeError::OtherWithCodeSpanned { code, span, .. }
            if code.as_str() == "E100" => *span,
        other => panic!("unexpected diagnostic {other:?}"),
    });
    let sites: List<_> = spans.iter().map(|s| (s.start, s.end)).collect();
    let expected: List<_> = source.match_indices("ABSENT")
        .map(|(offset, name)| (offset as u32, (offset + name.len()) as u32))
        .collect();
    assert_eq!(sites, expected);
}

#[test]
fn same_spelling_and_offset_in_distinct_declarations_keep_both_file_ids() {
    let providers = [
        ("left", "public type Alpha is Int{it > ABSENT};"),
        ("right", "public type Bravo is Int{it > ABSENT};"),
    ];
    let clients = "mount left.Alpha; mount right.Bravo; fn inspect(a: Alpha, b: Bravo) {}";
    let spans = diagnostics(&providers, clients, |error| match error {
        verum_types::TypeError::OtherWithCodeSpanned { code, span, .. }
            if code.as_str() == "E100" => *span,
        other => panic!("unexpected diagnostic {other:?}"),
    });
    assert_eq!(spans.len(), 2);
    assert_ne!(spans[0].file_id, spans[1].file_id);
    assert_eq!(spans[0].start, spans[1].start);
}
