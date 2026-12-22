//! T1663: complete current SemVer source → bootstrap unit → archive → metadata.
//!
//! Use the same target-selected source graph and interface prepass as
//! compile_core. Emit only the SemVer files and their local support files.
//! All SemVer bodies must have source provenance before and after the wire.
use super::*;
use crate::Session;
use verum_ast::{
    ItemKind, TypeKind, Visibility,
    decl::{ImplItemKind, ImplKind},
};
use verum_common::{List, Map, Text};
use verum_types::core_metadata::{CoreMetadata, TypeDescriptorKind, VariantPayload};
use verum_vbc::{
    Instruction, VbcModule,
    archive::ArchiveBuilder,
    types::{TypeId, TypeRef},
};

const VERSION_OWNER: &str = "core.base.semver";
const REQUIREMENT_OWNER: &str = "core.base.semver_constraint";
const BODY_OWNERS: &[&str] = &[
    "core.base.result",
    "core.base.maybe",
    "core.base.ordering",
    VERSION_OWNER,
    REQUIREMENT_OWNER,
];

fn declared_bodies(owner: &str, ast: &verum_ast::Module) -> List<(Text, Text)> {
    let mut expected = List::new();
    for item in &ast.items {
        match &item.kind {
            ItemKind::Function(function) if function.body.is_some() => {
                expected.push((owner.into(), function.name.name.clone()));
            }
            ItemKind::Impl(implementation) => {
                let target = match &implementation.kind {
                    ImplKind::Inherent(target) => target,
                    ImplKind::Protocol { for_type, .. } => for_type,
                };
                let TypeKind::Path(target) = &target.kind else {
                    panic!("the complete source fixture gained an unhandled impl target");
                };
                for item in &implementation.items {
                    if let ImplItemKind::Function(function) = &item.kind
                        && function.body.is_some()
                    {
                        expected.push((
                            owner.into(),
                            format!("{target}.{}", function.name.name).into(),
                        ));
                    }
                }
            }
            _ => {}
        }
    }
    assert!(
        !expected.is_empty(),
        "source body inventory cannot be empty"
    );
    expected
}

fn declaration_id(module: &VbcModule, owner: &str, name: &str) -> TypeId {
    module
        .types
        .iter()
        .find(|ty| {
            ty.origin_module.and_then(|id| module.get_string(id)) == Some(owner)
                && module
                    .get_string(ty.name)
                    .is_some_and(|written| written == name || written == format!("{owner}.{name}"))
        })
        .unwrap_or_else(|| panic!("missing exact declared type {owner}.{name}"))
        .id
}

fn assert_bodies(module: &VbcModule, expected: &[(Text, Text)], phase: &str) {
    let mut failures: List<Text> = List::new();
    for (owner, name) in expected {
        let candidates: List<_> = module
            .functions
            .iter()
            .filter(|function| {
                function.origin_module.and_then(|id| module.get_string(id)) == Some(owner.as_str())
                    && module.get_string(function.name).is_some_and(|written| {
                        written == name.as_str() || written == format!("{owner}.{name}")
                    })
            })
            .collect();
        if candidates.len() != 1 {
            failures.push(format!("{owner}.{name}: {} declared bodies", candidates.len()).into());
            continue;
        }
        let function = candidates[0];
        if !function.has_source_body || function.bytecode_length == 0 {
            failures.push(format!("{owner}.{name}: missing source-body provenance/bytes").into());
        }
        // A lenient panic stub clears provenance. Still decode its bytes so a
        // failed gate retains the actual unresolved dependency/body diagnostic.
        let start = function.bytecode_offset as usize;
        let end = start + function.bytecode_length as usize;
        let instructions = verum_vbc::bytecode::decode_instructions(&module.bytecode[start..end])
            .expect("selected body must decode independently of cached instructions");
        for instruction in &instructions {
            if let Instruction::Panic { message_id } = instruction
                && module
                    .get_string(verum_vbc::StringId(*message_id))
                    .is_some_and(|message| {
                        message.starts_with("[lenient] ")
                            && message.contains("compiled to panic-stub:")
                    })
            {
                failures.push(
                    format!(
                        "{owner}.{name}: {}",
                        module.get_string(verum_vbc::StringId(*message_id)).unwrap()
                    )
                    .into(),
                );
            }
        }
    }
    assert!(
        failures.is_empty(),
        "{phase} source body failures:\n{}",
        failures.join("\n")
    );
    eprintln!(
        "semver-source-archive: {phase} {} actual bodies",
        expected.len()
    );
}

fn assert_signatures(module: &VbcModule) {
    let constraint = declaration_id(module, REQUIREMENT_OWNER, "SemVerConstraint");
    let error = declaration_id(module, REQUIREMENT_OWNER, "SemVerConstraintError");
    let comparator = declaration_id(module, REQUIREMENT_OWNER, "SemVerComparator");
    let result = declaration_id(module, "core.base.result", "Result");
    let descriptor = module.get_type(constraint).unwrap();
    let payload = descriptor
        .variants
        .iter()
        .find(|variant| module.get_string(variant.name) == Some("Comparator"))
        .expect("parsed comparator is an actual declared variant");
    assert_eq!(payload.fields.len(), 1);
    assert_eq!(
        payload.fields[0].declaration_type,
        Some(TypeRef::Concrete(comparator))
    );
    for name in ["parse", "parse_cargo", "parse_extended"] {
        let function = module
            .functions
            .iter()
            .find(|function| {
                function.origin_module.and_then(|id| module.get_string(id))
                    == Some(REQUIREMENT_OWNER)
                    && module.get_string(function.name)
                        == Some(format!("{REQUIREMENT_OWNER}.{name}").as_str())
            })
            .unwrap_or_else(|| panic!("missing parser entry {name}"));
        assert!(matches!(
            function.visibility,
            verum_vbc::types::Visibility::Public
        ));
        assert_eq!(function.params.len(), 1);
        assert_eq!(
            function.return_type,
            TypeRef::Instantiated {
                base: result,
                args: List::from_iter([TypeRef::Concrete(constraint), TypeRef::Concrete(error)])
                    .into(),
            },
            "{name}: source return authority"
        );
    }
}

fn assert_metadata(metadata: &CoreMetadata) {
    for (owner, name, expected_fields) in [
        (
            VERSION_OWNER,
            "SemVer",
            &["major", "minor", "patch", "pre_release", "build_meta"][..],
        ),
        (
            REQUIREMENT_OWNER,
            "SemVerComparator",
            &["operator", "major", "minor", "patch", "pre_release"][..],
        ),
        (REQUIREMENT_OWNER, "MatchOptions", &["allow_prerelease"][..]),
    ] {
        let descriptor = metadata
            .types
            .get(&Text::from(format!("{owner}.{name}")))
            .unwrap_or_else(|| panic!("missing declared metadata {owner}.{name}"));
        assert_eq!(
            descriptor
                .origin_module_path
                .as_deref()
                .unwrap_or(descriptor.module_path.as_str()),
            owner
        );
        let TypeDescriptorKind::Record { fields } = &descriptor.kind else {
            panic!("declared {owner}.{name} must stay a record");
        };
        assert_eq!(
            fields
                .iter()
                .map(|field| field.name.as_str())
                .collect::<List<_>>()
                .as_slice(),
            expected_fields
        );
        for field in fields {
            assert!(
                !field.is_public,
                "{owner}.{name}.{} was publicized",
                field.name
            );
            assert_eq!(
                field.declared_visibility,
                Some(Visibility::Private),
                "{}.{} declaration policy",
                name,
                field.name
            );
        }
    }
    let descriptor = metadata
        .types
        .get(&Text::from(format!("{REQUIREMENT_OWNER}.SemVerConstraint")))
        .unwrap();
    let TypeDescriptorKind::Variant { cases } = &descriptor.kind else {
        panic!("constraint declaration must remain a variant type");
    };
    let payload = &cases
        .iter()
        .find(|case| case.name == "Comparator")
        .unwrap()
        .payload;
    assert!(
        matches!(payload, Some(VariantPayload::Tuple(types)) if types.len() == 1 && types[0] == "SemVerComparator"),
        "{payload:?}"
    );
}

#[test]
fn current_semver_sources_publish_real_bodies_signatures_and_private_fields() {
    let mut session = Session::new(Default::default());
    let config = CoreConfig::new(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../core"));
    let target = session.cfg_evaluator().config().clone();
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let BootstrapSources {
        mut groups,
        selected,
        ..
    } = pipeline
        .read_bootstrap_sources(
            &config,
            None,
            None,
            &mut pipeline.session.measure_phase("Stdlib discovery"),
        )
        .expect("target-selected standard library sources");

    // Admit the bodies against the complete declaration graph just like
    // check_core_sources. Parsing alone cannot supply checked purity evidence.
    let graph = crate::phases::semantic_analysis::SemanticAnalysisPhase::source_admission_registry(
        &selected,
        pipeline.session,
    )
    .expect("declaration registry for admission");
    // This archive emits only the SemVer unit. Collect its real support
    // interfaces from source, including the container and allocator owners.
    // Importing the complete platform here would also publish signatures
    // whose nominal types are only emitted by other executable units.
    let mut selected = selected;
    selected.retain(|(owner, _, _)| {
        BODY_OWNERS.contains(&owner.as_str())
            || matches!(
                owner.as_str(),
                "core"
                    | "core.base"
                    | "core.base.cell"
                    | "core.base.coercion"
                    | "core.base.error"
                    | "core.base.iterator"
                    | "core.base.memory"
                    | "core.base.ops"
                    | "core.base.panic"
                    | "core.base.primitives"
                    | "core.base.protocols"
                    | "core.collections"
                    | "core.collections.list"
                    | "core.collections.map"
                    | "core.collections.set"
                    | "core.collections.slice"
                    | "core.intrinsics.atomic"
                    | "core.intrinsics.memory"
                    | "core.mem.allocator"
                    | "core.mem.capability"
                    | "core.mem.epoch"
                    | "core.mem.header"
                    | "core.sync.atomic"
                    | "core.text"
                    | "core.text.text"
            )
    });
    pipeline
        .bootstrap_semantics()
        .admit_registered_sources(selected.as_mut_slice(), pipeline.session, &graph)
        .expect("admit real SemVer and its declaration dependencies");
    drop(graph);

    // Preserve the actual lexical exports, including reexports.
    crate::owned_source_semantics::register_sources_with_text(
        &pipeline.session.module_registry(),
        selected
            .iter()
            .map(|(owner, path, ast)| (owner.as_str(), path.as_str(), ast)),
        |id| {
            pipeline
                .session
                .get_source(id)
                .map(|file| file.source.clone())
        },
    )
    .expect("register selected source owners");
    let mut selected: Map<_, _> = selected
        .into_iter()
        .map(|(owner, _, ast)| (owner, ast))
        .collect();
    for (_, files) in &mut groups {
        files.retain_mut(|file| {
            let Some(ast) = selected.remove(&Text::from(file.owner.as_str())) else {
                return false;
            };
            file.ast = ast;
            true
        });
    }
    assert!(
        selected.is_empty(),
        "every selected source belongs to a bootstrap group"
    );
    pipeline
        .pre_register_canonical_static_methods(&groups)
        .expect("normal source-derived canonical method interfaces");
    pipeline
        .pre_register_source_free_functions(&groups)
        .expect("source-owned free function interfaces");
    let interfaces = pipeline
        .collect_core_declaration_interfaces(&groups, &config, &target)
        .expect("source-owned declaration graph");
    for (name, arity) in [
        ("Text.new", 0),
        ("Text.from_bytes", 1),
        ("Text.from_utf8_unchecked", 1),
        ("List.new", 0),
        ("Heap.new", 1),
    ] {
        assert_eq!(
            pipeline
                .global_function_registry
                .get(name)
                .unwrap()
                .param_count,
            arity,
            "actual dependency interface {name}"
        );
    }
    let (_, base) = groups
        .iter()
        .find(|(name, _)| name == "core.base")
        .expect("core.base");
    let files: List<_> = BODY_OWNERS
        .iter()
        .map(|owner| {
            base.iter()
                .find(|file| file.owner == *owner)
                .unwrap_or_else(|| panic!("missing selected body owner {owner}"))
        })
        .collect();
    let expected: List<_> = files
        .iter()
        .filter(|file| matches!(file.owner.as_str(), VERSION_OWNER | REQUIREMENT_OWNER))
        .flat_map(|file| declared_bodies(&file.owner, &file.ast))
        .collect();
    let unit = StdlibModule {
        name: "core.base".into(),
        source_files: files.iter().map(|file| file.path.clone()).collect(),
        dependencies: List::new().into(),
    };
    let asts: List<_> = files
        .iter()
        .map(|file| (file.owner.as_str(), &file.ast))
        .collect();
    let (module, count, unavailable) = pipeline
        .compile_core_module_from_ast(&unit, asts.as_slice(), &config, &target, &interfaces)
        .expect("actual source bootstrap producer");
    assert!(
        unavailable.is_empty(),
        "unexpected operations: {unavailable:?}"
    );
    assert!(
        count >= expected.len(),
        "source declarations cannot silently disappear"
    );
    assert_signatures(&module);
    assert_bodies(&module, expected.as_slice(), "source");
    let mut builder = ArchiveBuilder::new();
    builder.add_module("core.base", &module, &[]).unwrap();
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&builder.finish(), &mut bytes).unwrap();
    let archive = verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice())).unwrap();
    let decoded = archive.load_module("core.base").unwrap();
    assert_signatures(&decoded);
    assert_bodies(&decoded, expected.as_slice(), "decoded archive");
    // Check the standalone artifact first. A dependency's copy of the
    // declaration must not mask a missing field or widen private visibility.
    let own = crate::archive_metadata::archive_to_core_metadata_raw(&archive)
        .expect("project the decoded SemVer unit without any other metadata");
    assert_metadata(&own);

    // The standalone unit imports implementation contracts, not dependency
    // bodies. Project its metadata with the actual declaration interface so
    // every imported method has its declaring signature. The executable unit
    // above has already been checked on its own, before this metadata step.
    let mut projection = ArchiveBuilder::new();
    projection.add_module("core.base", &decoded, &[]).unwrap();
    for interface in &interfaces {
        assert!(interface.bytecode.is_empty());
        projection
            .add_module(&interface.name, interface, &[])
            .unwrap();
    }
    let metadata = crate::archive_metadata::archive_to_core_metadata(&projection.finish())
        .expect("valid metadata for SemVer and its source declaration dependencies");
    let metadata: CoreMetadata =
        bincode::deserialize(&bincode::serialize(&metadata).unwrap()).unwrap();
    assert_metadata(&metadata);
    eprintln!("semver-source-archive: complete");
}
