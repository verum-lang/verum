//! T1692: real record sources cross archive and metadata wires before field use.
use super::*;
use crate::Session;
use std::sync::Arc;
use verum_ast::ItemKind;
use verum_common::{List, Text};
use verum_fast_parser::FastParser;
use verum_types::{
    TypeChecker,
    core_metadata::{CoreMetadata, TypeDescriptorKind},
};
use verum_vbc::{
    archive::{ArchiveBuilder, VbcArchive},
    types::{TypeId, TypeRef},
};

const SOURCES: [(&str, &str); 2] = [
    (
        "core.field_alpha",
        "public type Packet is { public body: Int, public alpha_only: Int }; implement Packet { public fn new(body: Int) -> Packet { Packet { body, alpha_only: 3 } } }",
    ),
    (
        "core.field_beta",
        "public type Packet is { public body: Bool, public beta_only: Int }; implement Packet { public fn new(body: Bool) -> Packet { Packet { body, beta_only: 5 } } }",
    ),
];

fn parse(session: &Session, source: &str, path: PathBuf) -> verum_ast::Module {
    let file = session
        .load_source_string(source, path)
        .expect("register fixture source");
    FastParser::new()
        .parse_module_str(source, file)
        .expect("fixture grammar")
}

fn archive(reverse: bool) -> VbcArchive {
    let mut sources = SOURCES;
    if reverse {
        sources.reverse();
    }
    let mut session = Session::new(Default::default());
    let sources: List<_> = sources
        .into_iter()
        .map(|(group, source)| {
            let path = PathBuf::from(group.replace('.', "/")).join("mod.vr");
            let ast = parse(&session, &format!("module {group}; {source}"), path.clone());
            let owner = module_utils::source_file_module_path(group, &path, &ast);
            assert_eq!(owner, group);
            OwnedSourceFile { owner, path, ast }
        })
        .collect();
    let config = CoreConfig::new(".");
    {
        let registry = session.module_registry();
        let mut registry = registry.write();
        for OwnedSourceFile { owner, ast, .. } in &sources {
            let id = registry.allocate_id();
            let path = ModulePath::from_str(owner);
            let source = session
                .source_content(ast.file_id)
                .expect("registered source");
            let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), ast.file_id, source);
            info.exports = extract_exports_from_module(ast, id, &path).expect("source exports");
            registry.register(info);
        }
        resolve_specific_reexport_kinds(&mut registry).unwrap();
        resolve_glob_reexports(&mut registry).unwrap();
    }
    let mut pipeline = CompilationPipeline::new_core(&mut session, config.clone());
    let mut builder = ArchiveBuilder::new();
    for OwnedSourceFile { owner, path, ast } in &sources {
        let unit = StdlibModule {
            name: owner.clone(),
            source_files: List::from_iter([path.clone()]).into(),
            dependencies: List::new().into(),
        };
        let (module, _, unavailable) = pipeline
            .compile_core_module_from_ast(
                &unit,
                &[(owner.as_str(), ast)],
                &config,
                &verum_ast::cfg::TargetConfig::host(),
                &[],
            )
            .expect("actual bootstrap accepts fixture source");
        assert!(
            unavailable.is_empty(),
            "unexpected operations: {unavailable:?}"
        );
        builder
            .add_module(owner, &module, &[])
            .expect("archive publication");
        pipeline
            .compiled_stdlib_modules
            .insert(owner.as_str().into(), std::sync::Arc::new(module));
    }
    let mut bytes = List::new();
    verum_vbc::archive::write_archive(&builder.finish(), &mut bytes)
        .expect("archive serialization");
    verum_vbc::archive::read_archive(std::io::Cursor::new(bytes.as_slice()))
        .expect("archive decoding")
}

fn metadata(archive: &VbcArchive) -> CoreMetadata {
    let metadata =
        crate::archive_metadata::archive_to_core_metadata(archive).expect("valid archive metadata");
    bincode::deserialize(&bincode::serialize(&metadata).expect("metadata serialization"))
        .expect("metadata decoding")
}

fn assert_producer_fields(archive: &VbcArchive, metadata: &CoreMetadata) {
    for (owner, expected, own_field) in [
        ("core.field_alpha", TypeId::INT, "alpha_only"),
        ("core.field_beta", TypeId::BOOL, "beta_only"),
    ] {
        let module = archive
            .load_module(owner)
            .expect("source owner archive unit");
        let descriptor = module
            .types
            .iter()
            .find(|descriptor| {
                descriptor
                    .origin_module
                    .and_then(|id| module.get_string(id))
                    == Some(owner)
                    && module
                        .get_string(descriptor.name)
                        .is_some_and(|name| name.rsplit('.').next() == Some("Packet"))
            })
            .expect("declaring record in archive");
        let body = descriptor
            .fields
            .iter()
            .find(|field| module.get_string(field.name) == Some("body"))
            .expect("archive body field");
        assert_eq!(
            body.type_ref,
            TypeRef::Concrete(expected),
            "{owner}: archive body type"
        );
        let descriptor = metadata
            .types
            .get(&Text::from(format!("{owner}.Packet")))
            .expect("exact metadata owner");
        let TypeDescriptorKind::Record { fields } = &descriptor.kind else {
            panic!("not a record: {descriptor:?}")
        };
        let body = fields
            .iter()
            .find(|field| field.name == "body")
            .expect("metadata body field");
        assert_eq!(
            body.ty.as_str(),
            expected.well_known_name().unwrap(),
            "{owner}: metadata body type"
        );
        assert!(body.is_public, "fixture explicitly declares public fields");
        assert!(
            fields
                .iter()
                .any(|field| field.name == own_field && field.is_public)
        );
    }
}

fn check(metadata: CoreMetadata, source: &str, eager: bool) -> (TypeChecker, List<Text>) {
    let session = Session::new(Default::default());
    let ast = parse(&session, source, "consumer.vr".into());
    let registry = session.module_registry();
    // Load only the decoded archive's public surfaces. Eager elaboration
    // records registry dependencies, so it must see the same graph as mounts.
    let projected = verum_types::module_projection::project_modules(&metadata, None, |_| {
        registry.read().allocate_id()
    })
    .expect("project archived declarations");
    for module in projected {
        registry.write().register(module);
    }
    let metadata = Arc::new(metadata);
    let mut checker = TypeChecker::with_minimal_context();
    checker.set_module_registry(registry.clone());
    checker.set_current_module_path("consumer");
    if eager {
        checker.load_core_eager(metadata);
    } else {
        checker.register_primitives();
        checker.set_core_metadata(metadata);
    }
    checker.register_stdlib_types_for_module(&ast);
    let registry = registry.read().clone();
    for item in &ast.items {
        if let ItemKind::Mount(import) = &item.kind {
            checker
                .process_import(import, "consumer", &registry)
                .expect("both Packet aliases must resolve before testing field access");
        }
    }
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
    (checker, errors)
}

fn field_maps(checker: &TypeChecker) -> Text {
    [
        "__struct_fields_Packet",
        "__struct_fields_core.field_alpha.Packet",
        "core.field_alpha.__struct_fields_Packet",
        "__struct_fields_core.field_beta.Packet",
        "core.field_beta.__struct_fields_Packet",
    ]
    .into_iter()
    .map(|key| Text::from(format!("{key}={:?}", checker.lookup_type_for_testing(key))))
    .collect::<List<_>>()
    .join("; ")
    .into()
}

#[derive(Clone, Copy, Debug)]
enum Verdict {
    Accept,
    Mismatch,
    MissingField,
}

fn cases(bodies: &[&str], expected: Verdict) {
    let mut failures: List<Text> = List::new();
    for reverse in [false, true] {
        let archive = archive(reverse);
        let metadata = metadata(&archive);
        assert_producer_fields(&archive, &metadata);
        let mounts = if reverse {
            "mount core.field_beta.{Packet as B}; mount core.field_alpha.{Packet as A};"
        } else {
            "mount core.field_alpha.{Packet as A}; mount core.field_beta.{Packet as B};"
        };
        for eager in [false, true] {
            for body in bodies {
                let (checker, errors) = check(metadata.clone(), &format!("{mounts} {body}"), eager);
                let missing = errors
                    .iter()
                    .any(|error| error.contains("not found") || error.contains("UnknownField"));
                let matches = match expected {
                    Verdict::Accept => errors.is_empty(),
                    Verdict::Mismatch => {
                        !missing && errors.iter().any(|error| error.contains("Mismatch"))
                    }
                    Verdict::MissingField => missing,
                };
                if !matches {
                    failures.push(format!("reverse={reverse}, eager={eager}, expected={expected:?}, source={body}: {errors:?}; {}", field_maps(&checker)).into());
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn parsed_record_fields_survive_archive_and_metadata_wires_in_both_orders() {
    for reverse in [false, true] {
        let archive = archive(reverse);
        assert_producer_fields(&archive, &metadata(&archive));
    }
}

#[test]
fn archived_record_reads_preserve_the_declared_field_owner() {
    cases(
        &["fn first(value: &A) -> Int { value.body } fn second(value: &B) -> Bool { value.body }"],
        Verdict::Accept,
    );
}

#[test]
fn archived_record_writes_preserve_the_declared_field_owner() {
    cases(
        &[
            "fn first(value: &mut A) { value.body = 7; } fn second(value: &mut B) { value.body = true; }",
        ],
        Verdict::Accept,
    );
}

#[test]
fn archived_constructor_result_allows_field_read() {
    cases(
        &["fn first() -> Int { A.new(1).body } fn second() -> Bool { B.new(false).body }"],
        Verdict::Accept,
    );
}

#[test]
fn archived_constructor_result_allows_field_write_and_read() {
    cases(
        &[
            "fn first() -> Int { let mut value = A.new(1); value.body = 7; value.body } fn second() -> Bool { let mut value = B.new(false); value.body = true; value.body }",
        ],
        Verdict::Accept,
    );
}

#[test]
fn archived_record_writes_refuse_the_wrong_declared_field_type() {
    cases(
        &[
            "fn wrong(value: &mut A) { value.body = true; }",
            "fn wrong(value: &mut B) { value.body = 7; }",
        ],
        Verdict::Mismatch,
    );
}

#[test]
fn archived_record_read_and_write_refuse_sibling_only_fields() {
    cases(
        &[
            "fn wrong(value: &A) -> Int { value.beta_only }",
            "fn wrong(value: &mut A) { value.beta_only = 7; }",
            "fn wrong(value: &B) -> Int { value.alpha_only }",
            "fn wrong(value: &mut B) { value.alpha_only = 7; }",
        ],
        Verdict::MissingField,
    );
}

#[test]
fn archived_record_owner_cannot_be_replaced_by_a_sibling() {
    cases(&["fn wrong(value: A) -> B { value }"], Verdict::Mismatch);
}
