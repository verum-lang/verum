//! The embedded archive must match the host target and its own sidecars.
//! Neither its projected registry nor its dependency graph describes a
//! different stdlib supplied by a caller.

use std::{borrow::Cow, fs, path::Path, process::Command, sync::Arc};
use verum_ast::FileId;
use verum_compiler::{
    CompilationPipeline, CompilerOptions, Session,
    core_compiler::StdlibModuleResolver,
    embedded_stdlib::get_embedded_stdlib,
    embedded_stdlib_metadata::{
        decode_metadata, encode_metadata, get_runtime_metadata, runtime_metadata_bytes,
    },
    embedded_stdlib_vbc::get_runtime_archive,
    embedded_symbol_graph,
    pipeline::get_cached_stdlib_registry,
    precompile::{PrecompileConfig, precompile_stdlib},
    symbol_graph_baked::BakedSymbolGraph,
};

#[test]
fn embedded_archive_covers_target_sources_and_has_a_matching_symbol_index() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../core")
        .canonicalize()
        .unwrap();
    let session = Session::new(CompilerOptions::default());
    let mut resolver = StdlibModuleResolver::with_target(&root, session.target_config().clone());
    resolver.discover().expect("discover target stdlib");
    let sources = get_embedded_stdlib().expect("embedded sources");
    let archive = get_runtime_archive().expect("embedded bytecode");
    assert!(archive.is_stdlib() && archive.is_compressed());
    let graph = BakedSymbolGraph::from_bytes(Cow::Borrowed(
        embedded_symbol_graph::embedded_bytes().expect("embedded symbols"),
    ))
    .expect("symbol graph format");
    assert!(resolver.module_count() > 0);
    assert_eq!(graph.entry_count(), archive.index.len());
    assert!(graph.function_count() > 0);

    // A target can select a different roster from the development host.
    // Check names and actual contents, not a fixed count of modules.
    let mut files = 0;
    for module in resolver.modules_in_order() {
        let index = graph
            .entry_index(&module.name)
            .unwrap_or_else(|| panic!("missing {}", module.name));
        assert_eq!(archive.index[index as usize].name, module.name);
        for path in &module.source_files {
            let relative = path
                .strip_prefix(&root)
                .unwrap()
                .to_str()
                .unwrap()
                .replace('\\', "/");
            let source = sources
                .get_file(&relative)
                .unwrap_or_else(|| panic!("missing {relative}"));
            assert!(
                source.as_bytes() == fs::read(path).unwrap(),
                "stale {relative}"
            );
            files += 1;
        }
    }

    // Validate file-mounted units as well. A member can carry imports that
    // will only receive concrete function slots when the program is linked.
    for (index, entry) in archive.index.iter().enumerate() {
        assert_eq!(graph.entry_index(&entry.name), Some(index as u32));
        archive
            .load_module_by_index(index)
            .unwrap_or_else(|error| panic!("{}: {error}", entry.name));
    }
    for index in 0..graph.function_count() as u32 {
        assert!((graph.module_of_index(index) as usize) < archive.index.len());
        assert_eq!(
            graph.function_index(graph.function_name(index)),
            Some(index)
        );
    }
    let metadata = get_runtime_metadata().expect("embedded type information");
    assert!(!metadata.types.is_empty() && !metadata.functions.is_empty());
    // Declaration carriers contain JSON inside the binary sidecar. A valid
    // envelope alone cannot detect rounding introduced by a decoder.
    let restored = encode_metadata(&metadata).expect("re-encode the embedded declarations");
    let original = runtime_metadata_bytes();
    assert!(
        restored.as_slice() == original,
        "metadata round trip changed the sidecar ({} to {} bytes, first mismatch at {:?})",
        original.len(),
        restored.len(),
        original.iter().zip(&restored).position(|(a, b)| a != b),
    );
    eprintln!(
        "Verified {files} selected sources, {} bytecode modules and {} indexed functions",
        archive.index.len(),
        graph.function_count()
    );
}

#[test]
fn embedded_declarations_survive_file_and_project_registration() {
    // Both paths start with the implicit prelude. A registry change after
    // alias elaboration used to invalidate even a program with one print.
    get_runtime_metadata().expect("this gate requires the embedded stdlib");
    let root = tempfile::tempdir().unwrap();
    let input = root.path().join("main.vr");
    for (source, expected_error) in [
        (r#"fn main() { print("smoke"); }"#, None),
        (
            "fn fresh(n: Int) -> Text { Text.with_capacity(n) }
             fn main() { let t: Text = Text.new(); print(fresh(8)); }",
            None,
        ),
        (
            r#"fn main() {
                let bytes: List<Byte> = [0x41_u8];
                match Text.from_utf8(bytes.as_slice()) {
                    Result.Ok(text) => assert_eq(text, "A"),
                    Result.Err(_) => panic("valid ASCII"),
                }
            }"#,
            None,
        ),
        (
            "mount core.collections.list.List;
             fn count(items: List<Int>) -> Int { items.len() }
             fn main() { print(42); }",
            None,
        ),
        (
            "mount core.collections.list.List;
             fn count(items: List<Int>) -> Int { items.missing_count() }
             fn main() { print(42); }",
            Some("missing_count"),
        ),
        (
            "mount core.shell.escape.ShellEscape; fn main() { print(42); }",
            None,
        ),
        (
            "mount core.shell.escape.ShellFlavour; fn main() { print(42); }",
            None,
        ),
        (
            "mount core.shell.escape.{ShellEscape, ShellFlavour};
             fn render<T: ShellEscape>(item: T) -> Text { item.shell_quote(ShellFlavour.Posix) }
             fn main() { let n: Int = 29; print(render(n)); }",
            None,
        ),
        (
            "mount core.shell.escape.ShellFlavour;
             fn need() using [MissingConsumerContext] { print(42); }
             fn main() { print(42); }",
            Some("MissingConsumerContext"),
        ),
    ] {
        fs::write(&input, source).unwrap();
        for project in [false, true] {
            let mut session = Session::new(CompilerOptions {
                input: input.clone(),
                ..Default::default()
            });
            let mut pipeline = CompilationPipeline::new_check(&mut session);
            let result = if project {
                pipeline.check_project().map(|report| {
                    assert_eq!(report.files_checked, 1);
                    report.is_ok()
                })
            } else {
                pipeline.run_check_only().map(|()| true)
            };
            let checked = pipeline.session();
            let diagnostics = checked.diagnostics();
            let messages: verum_common::List<_> =
                diagnostics.iter().map(|d| d.message()).take(6).collect();
            assert_eq!(
                matches!(result, Ok(true)) && !checked.has_errors(),
                expected_error.is_none(),
                "source={source}, project={project}, result={result:?}, diagnostics={messages:?}"
            );
            if let Some(expected) = expected_error {
                assert!(
                    diagnostics
                        .iter()
                        .any(|d| d.is_error() && d.message().contains(expected)),
                    "unexpected rejection: {messages:?}"
                );
                assert!(
                    !diagnostics.iter().any(|d| d.is_error()
                        && (d.message().contains("ComputeDevice")
                            || d.message().contains("Random"))),
                    "unrelated context errors: {messages:?}"
                );
            }
        }
    }
}

#[test]
fn consecutive_checks_respect_the_selected_archive() {
    // The full-registry mode exercises publication. Normal mode exercises the
    // embedded reachability filter. Keep process-wide state local to each run.
    const CHILD: &str = "VERUM_TEST_ARCHIVE_ISOLATION";
    if std::env::var_os(CHILD).is_none() {
        for full in [false, true] {
            let mut command = Command::new(std::env::current_exe().unwrap());
            command
                .args(["--exact", "consecutive_checks_respect_the_selected_archive"])
                .env(CHILD, "1")
                .env_remove("VERUM_STDLIB_PATH")
                .env_remove("VERUM_NO_STDLIB_SCOPE")
                .env_remove("VERUM_FULL_STDLIB");
            if full {
                command.env("VERUM_FULL_STDLIB", "1");
            }
            assert!(
                command.status().unwrap().success(),
                "full registry = {full}"
            );
        }
        return;
    }

    for (selected, other) in [("alpha", "beta"), ("beta", "alpha")] {
        let sdk = tempfile::tempdir().unwrap();
        let config = PrecompileConfig {
            stdlib_path: sdk.path().join("core"),
            output_path: sdk.path().join("runtime.vbca"),
            target_triple: None,
            threads: None,
            verbose: false,
        };
        fs::create_dir_all(config.stdlib_path.join(selected)).unwrap();
        fs::write(
            config.stdlib_path.join("mod.vr"),
            format!("module core; public module prelude; public module {selected};"),
        )
        .unwrap();
        fs::write(
            config.stdlib_path.join("prelude.vr"),
            "module core.prelude; public type Amount is { public n: Int };",
        )
        .unwrap();
        fs::write(
            config.stdlib_path.join(selected).join("mod.vr"),
            format!("module core.{selected}; public type Entry is {{ public value: Int }};"),
        )
        .unwrap();
        let result = precompile_stdlib(&config).unwrap();
        assert!(result.errors.is_empty(), "{:?}", result.errors);
        let sidecar = fs::read(config.output_path.with_extension("core_metadata")).unwrap();
        let metadata = decode_metadata(&sidecar).unwrap();

        let project = tempfile::tempdir().unwrap();
        let input = project.path().join("main.vr");
        let source = format!(
            "mount core.{selected}.{{Entry}};\n\
             fn main() -> Int {{ let x = Amount {{ n: 42 }}; let item = Entry {{ value: x.n }}; item.value }}\n"
        );
        fs::write(&input, &source).unwrap();
        let mut session = Session::new(CompilerOptions {
            input,
            ..Default::default()
        });
        let mut pipeline = CompilationPipeline::new(&mut session);
        pipeline.set_stdlib_metadata(Arc::new(metadata));
        pipeline.run_check_only().unwrap();
        let checked = pipeline.session();
        assert!(!checked.has_errors(), "{:?}", checked.diagnostics());
        assert_eq!(
            checked.source_content(FileId::new(0)).unwrap().as_str(),
            source
        );
        let registry = checked.module_registry();
        let registry = registry.read();
        let owner = registry.get_by_path(&format!("core.{selected}")).unwrap();
        assert!(owner.file_id.is_dummy() && owner.ast.file_id.is_dummy());
        assert!(registry.get_by_path(&format!("core.{other}")).is_none());
        assert!(get_cached_stdlib_registry().is_none());
    }
}

#[test]
fn primitive_factory_lookup_checks_the_source_slot_including_its_parent() {
    use verum_common::Text;
    use verum_types::{TypeChecker, core_metadata::CoreMetadata};

    fn accepts(metadata: Arc<CoreMetadata>, source: &str) -> bool {
        let mut ast = verum_fast_parser::Parser::new(source)
            .parse_module()
            .unwrap();
        verum_ast::prelude::inject_implicit_prelude_mount(&mut ast);
        let mut registry = verum_modules::ModuleRegistry::new();
        for module in verum_types::module_projection::project_modules(&metadata, None, |_| {
            registry.allocate_id()
        })
        .unwrap()
        {
            registry.register(module);
        }
        let mut checker = TypeChecker::new_with_core(metadata);
        checker.set_module_registry_direct(registry);
        checker.set_current_module_path("factory_client.main");
        checker.seed_module_properties(&ast.items);
        checker.register_builtins();
        checker.register_stdlib_types_for_module(&ast);
        let mut errors = checker.prepare_module_declarations(&ast);
        for item in &ast.items {
            if let Err(error) = checker.check_item(item) {
                errors.push(error);
            }
        }
        errors.extend(checker.take_deferred_errors());
        errors.is_empty() && !checker.diagnostics().iter().any(|d| d.is_error())
    }

    let mut metadata = Arc::new(decode_metadata(runtime_metadata_bytes()).unwrap());
    let source = "fn make() -> Text { Text.new() }";
    assert!(accepts(metadata.clone(), source));
    assert!(accepts(
        metadata.clone(),
        "fn make(n: Int) -> Text { Text.with_capacity(n) }"
    ));
    assert!(!accepts(
        metadata.clone(),
        "fn make() -> Text { Text.with_capacity(false) }"
    ));
    assert!(!accepts(
        metadata.clone(),
        "fn main() { let decoded = Text.from_utf8(false); }"
    ));
    let name = Text::from("core.text.text.Text.new");
    let key = Text::from("Text.new");
    let descriptor = metadata.functions.get(&name).unwrap().clone();
    assert_eq!(descriptor.name, name);
    assert_eq!(metadata.functions.get(&key).unwrap().name, name);
    for mutation in ["name", "parent", "declaration"] {
        let mut changed = descriptor.clone();
        match mutation {
            "name" => changed.name = "core.text.text.Other.new".into(),
            "parent" => changed.parent_type = Some("core.collections.list.List".into()),
            "declaration" => {
                std::sync::Arc::make_mut(changed.source_signature.as_mut().unwrap()).name.name = "with_capacity".into();
            }
            _ => unreachable!(),
        }
        let entries = &mut Arc::get_mut(&mut metadata).unwrap().functions;
        entries.insert(key.clone(), changed.clone());
        entries.insert(name.clone(), changed);
        assert!(
            !accepts(metadata.clone(), source),
            "accepted altered {mutation}"
        );
    }
}

/// A decodable container can still fail when function identities are relocated.
/// Import every body in a fresh consumer so a previous member cannot supply a
/// missing declaration or hide a bad dispatch slot. External calls stay unlinked.
#[test]
fn every_embedded_member_can_relocate_its_declared_bodies() {
    use verum_vbc::{
        FunctionId,
        codegen::{CodegenConfig, VbcCodegen},
    };

    let archive = get_runtime_archive().expect("embedded bytecode");
    let mut total = 0;
    for (index, entry) in archive.index.iter().enumerate() {
        let module = archive
            .load_module_by_index(index)
            .unwrap_or_else(|error| panic!("{}: {error}", entry.name));
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("client"));
        consumer.import_archive_module_types(&module);
        consumer
            .check_source_declaration_error()
            .unwrap_or_else(|error| panic!("{} types: {error}", entry.name));
        // Reserve the first slot for the client entry point.
        let ids = module
            .functions
            .iter()
            .enumerate()
            .map(|(slot, f)| (f.id.0, FunctionId(u32::try_from(slot + 1).unwrap())))
            .collect();
        let copied = consumer.merge_archive_function_bodies(&module, &ids);
        consumer
            .check_source_declaration_error()
            .unwrap_or_else(|error| panic!("{} bodies: {error}", entry.name));
        assert_eq!(ids.len(), module.functions.len(), "{} IDs", entry.name);
        let expected = module
            .functions
            .iter()
            .filter(|f| f.bytecode_length > 0 || f.instructions.is_some())
            .count();
        assert_eq!(copied, expected, "{} dropped bodies", entry.name);
        total += copied;
    }
    assert!(total > 0);
    eprintln!(
        "Relocated {total} bodies from {} members",
        archive.index.len()
    );
}

#[test]
fn published_archive_keeps_constant_owners_and_visibility() {
    let metadata = get_runtime_metadata().expect("embedded stdlib metadata");
    // Public and private declarations of the same leaf share one archive
    // entry. A lookup by leaf or by entry alone cannot disambiguate them.
    let check = |owner: &str, name: &str, public: bool| {
        let key = verum_common::Text::from(format!("{owner}.{name}"));
        let descriptor = metadata
            .functions
            .get(&key)
            .unwrap_or_else(|| panic!("missing constant {key}"));
        assert!(descriptor.is_const, "{key}");
        assert_eq!(descriptor.name, key);
        assert_eq!(
            descriptor.origin_module_path.as_ref().map(|p| p.as_str()),
            Some(owner),
            "{key}"
        );
        assert_eq!(descriptor.is_public, public, "{key}");
    };
    for name in ["K", "H_INIT"] {
        check("core.hash.crypto.sha256", name, true);
        check("core.hash.crypto.sha512", name, false);
    }
    check("core.hash.crypto.sha384", "H_INIT", false);
    check("core.net.dns", "RCODE_REFUSED", false);
    check("core.net.http_parser", "LF", false);
    #[cfg(target_os = "linux")]
    check("core.sys.linux.time", "CLOCK_TAI", true);
}

#[test]
fn published_archive_preserves_protocol_owners_through_reexports() {
    let archive = get_runtime_archive().expect("embedded stdlib archive");
    let metadata = get_runtime_metadata().expect("embedded stdlib metadata");
    for (group, owner, name) in [
        ("core.math.rich_s", "core.math.rich_s.conditions", "RichS"),
        (
            "core.math.s_definable",
            "core.math.s_definable.class_s_s",
            "FormallySDefinable",
        ),
    ] {
        let index = archive
            .index
            .iter()
            .position(|entry| entry.name == group)
            .unwrap_or_else(|| panic!("missing archive entry {group}"));
        let module = archive.load_module_by_index(index).expect("decode entry");
        assert!(
            module.types.iter().any(|ty| {
                module.strings.get(ty.name) == Some(name)
                    && ty.origin_module.and_then(|id| module.strings.get(id)) == Some(owner)
            }),
            "missing {owner}.{name} in {group}"
        );
        for key in [format!("{group}.{name}"), format!("{owner}.{name}")] {
            let descriptor = metadata
                .types
                .get(&verum_common::Text::from(key.as_str()))
                .unwrap_or_else(|| panic!("missing metadata for {key}"));
            assert_eq!(descriptor.name.as_str(), name);
            assert!(descriptor.is_public, "{key}");
            assert_eq!(
                descriptor.origin_module_path.as_ref().map(|p| p.as_str()),
                Some(owner),
                "{key}"
            );
        }
    }
}

#[test]
fn published_reexport_is_needed_to_replay_h3_client() {
    use verum_common::Text;
    use verum_modules::ModuleRegistry;
    use verum_types::{TypeChecker, module_projection::project_modules};

    let archive = get_runtime_archive().expect("published SDK archive");
    assert!(archive.is_stdlib());
    let metadata = Arc::new(decode_metadata(runtime_metadata_bytes()).unwrap());
    let owner = Text::from("core.net.tls13.handshake");
    let route = |(local, original, target): &(Text, Text, Text)| {
        local == "ClientSession"
            && original == "ClientSession"
            && target == "core.net.tls13.handshake.resumption"
    };
    let leaves = metadata.module_reexports.get(&owner).expect("TLS exports");
    assert_eq!(leaves.iter().filter(|entry| route(entry)).count(), 1);
    let registry = ModuleRegistry::new();
    project_modules(&metadata, None, |_| registry.allocate_id()).unwrap();
    TypeChecker::validate_source_implementation_metadata(metadata.clone()).unwrap();

    // Change only this one edge. Keep the declarations and their visibility intact.
    let mut damaged = Arc::try_unwrap(metadata)
        .ok()
        .expect("validation retained the snapshot");
    let leaves = damaged.module_reexports.get_mut(&owner).unwrap();
    let slot = leaves.iter().position(route).unwrap();
    leaves.remove(slot);
    let error =
        TypeChecker::validate_source_implementation_metadata(Arc::new(damaged)).unwrap_err();
    let message = format!("{error:?}");
    assert!(
        message.contains("TypeNotFound")
            && message.contains("core.net.tls13.handshake.ClientSession"),
        "{message}"
    );
}

#[test]
fn detached_archive_cannot_reuse_embedded_reexports() {
    use verum_compiler::archive_metadata::archive_to_core_metadata;

    // Even a byte-identical copy has no authenticated companion. A stdlib
    // flag, module name or digest cannot grant access to the host graph.
    let archive = get_runtime_archive().expect("published SDK archive");
    let detached = archive.clone();
    let error = archive_to_core_metadata(&detached)
        .err()
        .expect("a detached archive has no proof of a public mount");
    assert!(
        error.contains("TypeNotFound") && error.contains("core.net.tls13.handshake.ClientSession"),
        "{error}"
    );
}

#[test]
fn published_implementation_replays_only_with_its_public_reexport_evidence() {
    use verum_common::Text;
    use verum_compiler::archive_metadata::archive_to_core_metadata;
    use verum_modules::ModuleRegistry;
    use verum_types::{TypeChecker, module_projection::project_modules};
    use verum_vbc::archive::read_archive_from_file;

    let root = tempfile::tempdir().unwrap();
    let core = root.path().join("core");
    for (name, source) in [
        (
            "mod.vr",
            "module core; public module facade; public module other; public module consumer;",
        ),
        (
            "facade/mod.vr",
            "module core.facade; public module leaf; public mount .leaf.{PacketStamp}; mount .leaf.{LocalStamp};",
        ),
        (
            "facade/leaf.vr",
            "module core.facade.leaf; public type PacketStamp is { public value: Int }; public type LocalStamp is { public value: Bool };",
        ),
        (
            "other/mod.vr",
            "module core.other; public type PacketStamp is { public value: Bool };",
        ),
        (
            "consumer/mod.vr",
            r#"
            module core.consumer;
            public type ReceiverBox is { public value: Int };
            implement ReceiverBox {
                public fn accept(&self, stamp: core.facade.PacketStamp) -> Int { stamp.value }
            }
        "#,
        ),
    ] {
        let path = core.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, source).unwrap();
    }
    let config = PrecompileConfig::for_source(core, root.path());
    precompile_stdlib(&config).expect("publish a source-bound archive and sidecars");
    let archive = read_archive_from_file(&config.output_path).unwrap();
    let bytes = std::fs::read(config.output_path.with_extension("core_metadata")).unwrap();
    drop(root); // Replay the published objects after the source tree is gone.

    let metadata = decode_metadata(&bytes).unwrap();
    let facade = Text::from("core.facade");
    let leaves = metadata.module_reexports.get(&facade).expect("facade");
    assert!(
        leaves
            .iter()
            .any(|(local, declared, owner)| local == "PacketStamp"
                && declared == "PacketStamp"
                && owner == "core.facade.leaf")
    );
    assert!(!leaves.iter().any(|(local, _, _)| local == "LocalStamp"));
    let registry = ModuleRegistry::new();
    project_modules(&metadata, None, |_| registry.allocate_id()).unwrap();
    TypeChecker::validate_source_implementation_metadata(Arc::new(metadata.clone())).unwrap();

    // A foreign declaration with the same leaf cannot replace a missing route.
    let mut missing = metadata.clone();
    missing.module_reexports.remove(&facade);
    let error =
        TypeChecker::validate_source_implementation_metadata(Arc::new(missing)).unwrap_err();
    assert!(
        format!("{error:?}").contains("core.facade.PacketStamp"),
        "{error:?}"
    );

    // Validate publication at the same boundary that rejects conflicting exports.
    let mut duplicate = metadata;
    duplicate.module_reexports.get_mut(&facade).unwrap().push((
        "PacketStamp".into(),
        "PacketStamp".into(),
        "core.other".into(),
    ));
    let error = project_modules(&duplicate, None, |_| registry.allocate_id())
        .err()
        .expect("conflicting public owners cannot publish");
    assert!(
        format!("{error:?}").contains("conflicting metadata export core.facade.PacketStamp"),
        "{error:?}"
    );

    // Independent archives must not borrow the host SDK's re-export graph.
    let error = archive_to_core_metadata(&archive)
        .err()
        .expect("VBCA 1.0–1.2 lack public mount evidence");
    assert!(
        error.contains("TypeNotFound") && error.contains("core.facade.PacketStamp"),
        "{error}"
    );
}
